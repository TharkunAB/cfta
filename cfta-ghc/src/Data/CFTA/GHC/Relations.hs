{-# LANGUAGE OverloadedStrings #-}

{- | The rules of indexed relations and the equations of the functions in
their indices, read from GHC's types as values of
"Data.CFTA.Gen.Dependent.Relation". See Note [Relations from GHC].

The frontend plugin of this module loads the modules of a program and
writes the rules and the equations of the relations that it names:

> ghc --frontend Data.CFTA.GHC.Relations -package cfta-ghc -v0 -outputdir OUT \
>     -ffrontend-opt HasType DHCore/Typing.hs

The output is the 'show' of a value of the type
@('Map' 'Name' ['Rule'], 'Equations')@. A program that generates
derivations reads it, adds the modes of its relations, and does not link
GHC.

The module builds only with the GHC 10.1 of the fork.
-}
module Data.CFTA.GHC.Relations (
    relationsOf,
    frontendPlugin,
) where

import Control.Monad (when)
import Control.Monad.IO.Class (liftIO)
import Data.Foldable (toList, traverse_)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (isNothing)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)

import Data.CFTA.GHC.Dependent (branches, componentOf, equationsOf, functionName, isDatatype, nameOf, reachableBy)
import Data.CFTA.GHC.Internal.Compat (constructorType)
import Data.CFTA.Gen.Dependent.Index (Equation (..), Equations, Index (..), Name, Result (..), Type (..))
import Data.CFTA.Gen.Dependent.Relation (Premise (..), Rule (..))
import Data.CFTA.Gen.Synthesis.Dependent (Component (..), Parameter (..))
import GHC (
    DynFlags (ghcLink, ghcMode),
    Ghc,
    GhcLink (NoLink),
    GhcMode (CompManager),
    InteractiveImport (IIDecl),
    LoadHowMuch (LoadAllTargets),
    Phase,
    TyThing (ATyCon),
    failed,
    getModuleGraph,
    getSessionDynFlags,
    guessTarget,
    load,
    lookupName,
    mgModSummaries,
    ms_mod_name,
    parseName,
    setContext,
    setSessionDynFlags,
    setTargets,
 )
import GHC.Core.DataCon (DataCon)
import GHC.Core.TyCon (TyCon, isFamilyTyCon, isPromotedDataCon_maybe, tyConDataCons)
import GHC.Hs.ImpExp (simpleImportDecl)
import GHC.Plugins (FrontendPlugin (..), defaultFrontendPlugin)
import GHC.Types.Unique (getKey, getUnique)

{- Note [Relations from GHC]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A relation is a GADT whose indices are index terms. Each constructor is a
rule: its fields, in order, are the premises, and the indices of its result
type are the conclusion. For

    TyApp :: HasType sig n g f (TArr a b) -> HasType sig n g e a -> HasType sig n g (EApp f e) b

the rule TyApp of HasType has two premises of HasType. The plugin's
translation (componentOf in "Data.CFTA.GHC.Dependent") gives the types of
the fields and of the result.

relationsOf starts from the given relations and adds the relation of each
premise. It also takes the equations of each function that an index or an
equation calls. The functions are closed families of the fork. A module
that calls a function of another module sees its equations only when that
module exports its body, as in @instTy (..)@.

The generator and the decoders depend on each rule, so relationsOf does not
drop a rule or a function. It gives an error for:
  * a field that is not a relation applied to index terms, for example a
    foreach field (IsNat in DHCore.Dep.Sig) or a function;
  * a function that a rule or an equation calls, without equations that
    translate. The fork keeps some functions uninterpreted in types, as
    U:coRight in the rule SPush of DHCore.Dep.Step; such a function has
    no equations;
  * two datatypes, two functions, or two promoted constructors with one
    name, because the output names them by their names only.

The output has no modes. The modes are a property of a use of a relation,
not of the relation: a generator of terms and a checker of terms use
HasType with different modes.
-}

{- | The rules of the given relations and of the relations of their
premises, by relation, and the equations of the functions that the rules
call. See Note [Relations from GHC].
-}
relationsOf :: [TyCon] -> Either [Text] (Map Name [Rule], Equations)
relationsOf roots
    | null errors = Right (rules, equations)
    | otherwise = Left errors
  where
    constructors = reachableBy (getKey . getUnique) roots
    datatypes = filter isDatatype constructors
    families = filter isFamilyTyCon constructors
    promoted = filter (not . null . isPromotedDataCon_maybe) constructors
    byName = Map.fromList [(nameOf datatype, datatype) | datatype <- datatypes]
    (relations, ruleErrors) = closure Set.empty (map nameOf roots)
    rules = Map.fromList relations
    translated = Map.fromList [result | family <- families, Just result <- [equationsOf family]]
    called = calledFrom Set.empty (concatMap ruleCalls (concat (Map.elems rules)))
    equations = Map.restrictKeys translated called
    errors =
        clashes "datatypes" (map nameOf datatypes)
            <> clashes "functions" (map functionName families)
            <> clashes "promoted constructors" (map nameOf promoted)
            <> ruleErrors
            <> [missing name | name <- Set.toList called, not (Map.member name translated)]

    -- The relations of the names and of their premises.
    closure _ [] = ([], [])
    closure seen (name : rest)
        | name `Set.member` seen = closure seen rest
        | otherwise =
            let (found, problems, next) = case Map.lookup name byName of
                    Nothing -> ([], [name <> " is not a datatype"], [])
                    Just datatype ->
                        let results = map ruleOf (tyConDataCons datatype)
                            good = [rule | Right rule <- results]
                         in ( [(name, good)]
                            , concat [problem | Left problem <- results]
                            , [premiseRelation premise | rule <- good, premise <- rulePremises rule]
                            )
                (more, moreProblems) = closure (Set.insert name seen) (rest <> next)
             in (found <> more, problems <> moreProblems)

    -- The functions that the names call, with them.
    calledFrom seen [] = seen
    calledFrom seen (name : rest)
        | name `Set.member` seen = calledFrom seen rest
        | otherwise =
            calledFrom
                (Set.insert name seen)
                (concat [resultCalls (equationResult equation) | equation <- Map.findWithDefault [] name translated] <> rest)

    missing name
        | Just function <- Text.stripPrefix "U:" name =
            "the fork keeps the function " <> function <> " uninterpreted in types (" <> name <> "), so it has no equations"
        | any (\family -> functionName family == name && not (null (branches family))) families =
            "the equations of " <> name <> " do not translate"
        | otherwise = "the function " <> name <> " has no equations: does its module export its body, as " <> name <> " (..)?"

    clashes what names =
        [ "two " <> what <> " have the name " <> name
        | (name, count) <- Map.toList (Map.fromListWith (+) [(name, 1 :: Int) | name <- names])
        , count > 1
        ]

-- | The rule of a constructor of a relation. See Note [Relations from GHC].
ruleOf :: DataCon -> Either [Text] Rule
ruleOf dataCon = case componentOf name (constructorType dataCon) of
    Nothing -> Left ["the type of " <> name <> " does not translate"]
    Just component ->
        let parameters = componentParameters component
            premises = map premiseOf parameters
            problems =
                [ name <> ": the field " <> Text.pack (show parameter) <> " is not a relation applied to index terms"
                | (parameter, Nothing) <- zip parameters premises
                ]
         in case (sequence premises, indicesOf (componentResult component)) of
                (Just premises', Just (_, conclusion)) -> Right (Rule name premises' conclusion)
                (_, conclusion) -> Left (problems <> [name <> ": the result type does not have index terms" | isNothing conclusion])
  where
    name = nameOf dataCon
    premiseOf parameter = case parameter of
        Argument typ -> uncurry Premise <$> indicesOf typ
        Foreach _ _ -> Nothing
    indicesOf typ = case typ of
        TCon relation arguments -> (,) relation <$> traverse indexOf arguments
        _ -> Nothing
    indexOf typ = case typ of
        TIndex index -> Just index
        _ -> Nothing

-- | The functions that a rule calls.
ruleCalls :: Rule -> [Name]
ruleCalls rule = concatMap indexCalls (concatMap premiseIndices (rulePremises rule) <> ruleConclusion rule)

-- | The functions that the result of an equation calls.
resultCalls :: Result -> [Name]
resultCalls result = case result of
    IndexResult index -> indexCalls index
    TypeResult typ -> typeCalls typ
  where
    typeCalls typ = case typ of
        TCon _ arguments -> concatMap typeCalls arguments
        TVar _ -> []
        TIndex index -> indexCalls index

-- | The functions that an index term calls.
indexCalls :: Index -> [Name]
indexCalls index = case index of
    IVar _ -> []
    ICon _ arguments -> concatMap indexCalls arguments
    ICall function arguments -> function : concatMap indexCalls arguments

-- | The frontend plugin. See the module header.
frontendPlugin :: FrontendPlugin
frontendPlugin = defaultFrontendPlugin{frontend = run}

{- | Load the modules, find the relations of the names, and print their rules
and equations, or the errors.
-}
run :: [String] -> [(String, Maybe Phase)] -> Ghc ()
run names sources = do
    -- GHC runs a frontend plugin in one-shot mode, which does not search
    -- the import paths for the modules of the program.
    flags <- getSessionDynFlags
    _ <- setSessionDynFlags flags{ghcMode = CompManager, ghcLink = NoLink}
    targets <- traverse (\(source, phase) -> guessTarget source Nothing phase) sources
    setTargets targets
    loaded <- load LoadAllTargets
    when (failed loaded) (liftIO exitFailure)
    graph <- getModuleGraph
    setContext [IIDecl (simpleImportDecl (ms_mod_name summary)) | summary <- mgModSummaries graph]
    roots <- traverse root names
    case relationsOf roots of
        Left errors -> liftIO (traverse_ (hPutStrLn stderr . Text.unpack) errors >> exitFailure)
        Right output -> liftIO (print output)
  where
    root name = do
        found <- parseName name
        things <- traverse lookupName (toList found)
        case [constructor | Just (ATyCon constructor) <- things] of
            [constructor] -> pure constructor
            _ -> liftIO (hPutStrLn stderr ("no single type constructor " <> name) >> exitFailure)
