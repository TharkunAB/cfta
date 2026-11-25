{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

{- | A typed-hole plugin for the Dependent Haskell fork of GHC: proofs and
programs for holes with dependent types, from the proof search of
"Data.CFTA.Gen.Synthesis.Dependent".

> {-# OPTIONS_GHC -fplugin=Data.CFTA.GHC.Dependent #-}

The plugin goes in the pragma of the module with the holes, and the module
typechecks only (-fno-code): with a plugin, the fork turns off the source
tables of the modules that it compiles (entry 6 of pita-notes.md in the
fork's checkout).

For each hole, the plugin translates the hole to a problem of the proof
search (see Note [A hole as a problem]), and gives the search's candidates
as fits before GHC's own fits. A hole that does not translate gets GHC's
fits only.

> -fplugin-opt=Data.CFTA.GHC.Dependent:fits=6    the number of fits
> -fplugin-opt=Data.CFTA.GHC.Dependent:debug     print each hole's problem

The module builds only with the GHC 10.1 of the fork.
-}
module Data.CFTA.GHC.Dependent (
    plugin,
) where

import Control.Applicative ((<|>))
import Control.Exception (SomeException, try)
import Control.Monad (guard, when)
import Control.Monad.IO.Class (liftIO)
import Data.Char (isDigit)
import Data.Function (on)
import Data.List (isPrefixOf, nubBy)
import qualified Data.Map.Strict as Map
import Data.Maybe (catMaybes, listToMaybe, mapMaybe)
import qualified Data.Set as Set
import Data.Text (Text)
import qualified Data.Text as Text
import Data.Word (Word64)
import System.IO (hPutStrLn, stderr)
import Text.Read (readMaybe)

import Data.CFTA.GHC.Internal.Compat (constructorType, liftedTypeKind)
import Data.CFTA.Gen.Synthesis.Dependent (
    Component (..),
    Equation (..),
    Index (..),
    Induction (..),
    Parameter (..),
    Pattern (..),
    Problem (..),
    Scheme (..),
    defaultLimits,
 )
import qualified Data.CFTA.Gen.Synthesis.Dependent as Dependent
import GHC.Core.Coercion.Axiom (CoAxBranch (..), closedTyFamCoAxiom_maybe, coAxiomBranches, fromBranches)
import GHC.Core.ConLike (ConLike (RealDataCon))
import GHC.Core.DataCon (dataConTyCon)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Rep (Type (..))
import GHC.Core.TyCon (
    FamTyConFlav (ClosedTypeFamilyTyCon),
    TyCon,
    famTyConFlav_maybe,
    isAlgTyCon,
    isClassTyCon,
    isFamilyTyCon,
    isPromotedDataCon_maybe,
    isVisibleTyConBinder,
    tyConBinders,
    tyConDataCons,
    tyConResKind,
 )
import GHC.Core.Type (coreView, filterOutInvisibleTypes, tyConsOfType, typeKind)
import GHC.Data.Bag (bagToList, listToBag, mapBag, unitBag)
import GHC.Data.OrdList (fromOL)
import GHC.Driver.Env (runHsc)
import GHC.Driver.Main (hscParseExpr)
import GHC.Hs (GhcRn, HsConDetails (InfixCon, PrefixCon), HsMatchContext (FunRhs, mc_fun), LPat, Match (..), Pat (..))
import GHC.Plugins (CommandLineOption, Plugin (..), defaultPlugin, purePlugin)
import GHC.Rename.Expr (rnLExpr)
import GHC.Tc.Errors.Hole.FitTypes (HoleFit (RawHoleFit), HoleFitCandidate (..), TypedHole (..))
import GHC.Tc.Errors.Hole.Plugin (HoleFitPlugin (..), HoleFitPluginR (..))
import GHC.Tc.Errors.Types (TcRnMessage)
import GHC.Tc.Gen.Expr (tcCheckMonoExpr)
import GHC.Tc.Solver (simplifyTopWanteds)
import GHC.Tc.Solver.Monad (runTcSEarlyAbort)
import GHC.Tc.Types (TcGblEnv (tcg_dus), TcTyThing (AGlobal, ATcId, tct_id))
import GHC.Tc.Types.BasicTypes (TcBinder (TcIdBndr))
import GHC.Tc.Types.Constraint (Hole (..), Implication (..), addSimples, isSolvedWC, mkImplicWC, mkNonCanonical)
import GHC.Tc.Types.CtLoc (ctLocEnv, ctl_bndrs, ctl_ctxt)
import GHC.Tc.Types.ErrCtxt (HsCtxt (MatchInCtxt))
import GHC.Tc.Utils.Env (tcExtendIdEnv, tcLookup)
import GHC.Tc.Utils.Monad (
    TcM,
    captureConstraints,
    getGblEnv,
    getLocalRdrEnv,
    getTcLevel,
    getTopEnv,
    liftZonkM,
    newTcEvBinds,
    newTcRef,
    readTcRef,
    setLocalRdrEnv,
    setTcLevel,
    tryTc,
    writeTcRef,
 )
import GHC.Tc.Utils.TcMType (cloneWantedCtEv)
import GHC.Tc.Zonk.TcType (zonkTcType)
import GHC.Types.Error (
    Diagnostic (diagnosticMessage),
    MsgEnvelope (errMsgDiagnostic),
    defaultDiagnosticOpts,
    errorsFound,
    getErrorMessages,
 )
import GHC.Types.Id (Id, idName, idType, setIdName)
import GHC.Types.Name (Name, NamedThing, getOccName, getOccString, tidyNameOcc)
import GHC.Types.Name.Reader (extendLocalRdrEnvList, greName)
import GHC.Types.Name.Set (
    DefUses,
    NameSet,
    intersectsNameSet,
    isEmptyNameSet,
    minusNameSet,
    nameSetElemsStable,
    unionNameSet,
    unionNameSets,
    unitNameSet,
 )
import GHC.Types.SrcLoc (unLoc)
import GHC.Types.TyThing (TyThing (AConLike, AnId))
import GHC.Types.Unique (Uniquable, getKey, getUnique)
import GHC.Types.Unique.Set (nonDetEltsUniqSet)
import GHC.Types.Var (Var, VarBndr (Bndr), binderVar, isId, isVisibleFunArg, varType)
import GHC.Utils.Error (formatBulleted)
import GHC.Utils.Outputable (SDoc, showPprUnsafe, text)

-- | The plugin: proof search for typed holes.
plugin :: Plugin
plugin =
    defaultPlugin
        { holeFitPlugin = fmap holeFits . readOptions
        , pluginRecompile = purePlugin
        }

-- | The options of the plugin: the number of fits, and whether to print each hole's problem.
data Options = Options
    { optionFits :: Int
    , optionDebug :: Bool
    }

-- | The options from the command line: @fits=N@ (six by default) and @debug@.
readOptions :: [CommandLineOption] -> Maybe Options
readOptions = foldl (\options option -> options >>= set option) (Just (Options 6 False))
  where
    set option options = case break (== '=') option of
        ("fits", '=' : value) -> (\count -> options{optionFits = count}) <$> readMaybe value
        ("debug", "") -> Just options{optionDebug = True}
        _ -> Nothing

{- | The plugin with some options. GHC gives the candidates of a hole before
its fits, and the plugin keeps them for the fits.
-}
holeFits :: Options -> HoleFitPluginR
holeFits options =
    HoleFitPluginR
        { hfPluginInit = newTcRef []
        , hfPluginRun = \reference ->
            HoleFitPlugin
                { candPlugin = \_ candidates -> candidates <$ writeTcRef reference candidates
                , fitPlugin = \hole fits -> do
                    candidates <- readTcRef reference
                    found <- proofs options candidates hole
                    pure ([RawHoleFit (text (Text.unpack fit)) | fit <- found] <> fits)
                }
        , hfPluginStop = const (pure ())
        }

{- | The proofs of a hole: at most the given number, each one that GHC
accepts (see Note [Checking candidates]). The case splits come only when the
search finds no proof without one, because a lemma that proves the goal also
proves each branch.
-}
proofs :: Options -> [HoleFitCandidate] -> TypedHole -> TcM [Text]
proofs options candidates hole = case th_hole hole of
    Nothing -> pure []
    Just hole' -> do
        goal <- liftZonkM (zonkTcType (hole_ty hole'))
        let environment = ctLocEnv (hole_loc hole')
            enclosing = listToMaybe [found | MatchInCtxt match <- ctl_ctxt environment, Just found <- [clause match]]
            bound = [identifier | TcIdBndr identifier _ <- ctl_bndrs environment]
            identifiers = bound <> aliases goal bound (maybe [] (concatMap patternVariables . snd) enclosing)
        locals <- traverse zonked identifiers
        groups <- tcg_dus <$> getGblEnv
        let function = listToMaybe [unLoc name | MatchInCtxt match <- ctl_ctxt environment, FunRhs{mc_fun = name} <- [m_ctxt match]]
            circular = Set.fromList (maybe [] (map nameOf . nameSetElemsStable . users groups) function)
        globals <- filter ((`Set.notMember` circular) . fst) . catMaybes <$> traverse lookupCandidate candidates
        let names =
                Map.fromList
                    [ (getKey (getUnique variable), nameOf variable)
                    | variable <- identifiers <> concatMap (variablesOf . snd) locals
                    ]
            context =
                Context
                    { contextGoal = goal
                    , contextLocals = locals
                    , contextGlobals = globals
                    , contextClause = enclosing
                    , contextNames = names
                    }
            problem = holeProblem context
        when (optionDebug options) . liftIO . hPutStrLn stderr $ case problem of
            Nothing -> "PiTA: the goal does not translate: " <> showPprUnsafe goal
            Just problem' ->
                let found = Dependent.search defaultLimits problem'
                 in show problem' <> "\nPiTA: " <> show (Dependent.searchStates found) <> " states"
        case problem of
            Nothing -> pure []
            Just problem' ->
                firstAccepted (optionFits options) (logged identifiers goal) $
                    case Dependent.candidates defaultLimits problem' of
                        [] -> Dependent.splits defaultLimits problem'
                        direct -> direct
  where
    logged identifiers goal text' = do
        reason <- rejection hole identifiers goal text'
        case reason of
            Just why | optionDebug options -> liftIO (hPutStrLn stderr ("PiTA: GHC rejects " <> Text.unpack text' <> ": " <> why))
            _ -> pure ()
        pure (null reason)
    zonked identifier = (,) (nameOf identifier) <$> liftZonkM (zonkTcType (idType identifier))
    clause :: Match GhcRn body -> Maybe (Text, [LPat GhcRn])
    clause match = case m_ctxt match of
        FunRhs{mc_fun = function} -> Just (nameOf (unLoc function), unLoc (m_pats match))
        _ -> Nothing

{- | The definitions of the module that use a definition, directly or through
other definitions, with the definition: from the definitions and the uses of
the module's binding groups. A component that uses the definition of the
hole typechecks in place of the hole, and loops. A binding group that holds
a definition uses it.
-}
users :: DefUses -> Name -> NameSet
users groups name = go (unitNameSet name)
  where
    go found
        | isEmptyNameSet (found' `minusNameSet` found) = found
        | otherwise = go found'
      where
        found' =
            unionNameSets
                (found : [defs | (Just defs, uses) <- fromOL groups, intersectsNameSet (defs `unionNameSet` uses) found])

-- | The first texts that a check accepts: at most the given number.
firstAccepted :: Int -> (Text -> TcM Bool) -> [Text] -> TcM [Text]
firstAccepted count check texts = case texts of
    text' : rest
        | count > 0 -> do
            accepted <- check text'
            if accepted
                then (text' :) <$> firstAccepted (count - 1) check rest
                else firstAccepted count check rest
    _ -> pure []

{- Note [Checking candidates]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The search decides a candidate with its own normal forms, and GHC can reject
a candidate that the search accepts: GHC orients a given between two stuck
calls in one direction, so that the case chain of PLFH's foldrPlusSeed does
not typecheck, and its term form does. So the plugin checks each candidate
as GHC's own hole fits check an identifier (tcCheckHoleFit): it parses the
text, renames it with the local variables of the hole in scope, checks it
against the hole's type, and solves the wanteds under the hole's
implications. A candidate with an error or an unsolved wanted is not a fit.
-}

{- | Why GHC rejects a text in place of the hole, with the given local
variables in scope, or 'Nothing' when GHC accepts it. See Note [Checking
candidates].
-}
rejection :: TypedHole -> [Id] -> Type -> Text -> TcM (Maybe String)
rejection hole locals goal source = do
    environment <- getTopEnv
    parsed <- liftIO (try (runHsc environment (hscParseExpr (Text.unpack source))))
    case parsed of
        Left (exception :: SomeException) -> pure (Just (show exception))
        Right expression -> do
            (remaining, messages) <- tryTc $ do
                names <- getLocalRdrEnv
                (renamed, _) <- setLocalRdrEnv (extendLocalRdrEnvList names (map idName locals)) (rnLExpr expression)
                level <- case th_implics hole of
                    innermost : _ -> pure (ic_tclvl innermost)
                    [] -> getTcLevel
                (_, wanteds) <- setTcLevel level . captureConstraints . tcExtendIdEnv locals $ tcCheckMonoExpr renamed goal
                relevants <- traverse cloneWantedCtEv (bagToList (th_relevant_cts hole))
                binds <- newTcEvBinds
                let wrap constraints implication = mkImplicWC (unitBag implication{ic_wanted = constraints, ic_binds = binds})
                    wrapped = foldl wrap (addSimples wanteds (mapBag mkNonCanonical (listToBag relevants))) (th_implics hole)
                runTcSEarlyAbort (simplifyTopWanteds wrapped)
            pure $ case remaining of
                _
                    | errorsFound messages ->
                        Just (concatMap (showPprUnsafe . message) (bagToList (getErrorMessages messages)))
                Just wanteds | isSolvedWC wanteds -> Nothing
                Just wanteds -> Just ("unsolved: " <> showPprUnsafe wanteds)
                Nothing -> Just "the check failed"

-- | The text of an error of the typechecker.
message :: MsgEnvelope TcRnMessage -> SDoc
message = formatBulleted . diagnosticMessage (defaultDiagnosticOpts @TcRnMessage) . errMsgDiagnostic

-- | The name and the type of a candidate of GHC's hole fits.
lookupCandidate :: HoleFitCandidate -> TcM (Maybe (Text, Type))
lookupCandidate candidate = case candidate of
    IdHFCand identifier -> pure (Just (named identifier))
    GreHFCand element -> byName (greName element)
    NameHFCand name -> byName name
  where
    named identifier = (nameOf identifier, idType identifier)
    byName :: Name -> TcM (Maybe (Text, Type))
    byName name = do
        (thing, _) <- tryTc (tcLookup name)
        pure $ case thing of
            Just ATcId{tct_id = identifier} -> Just (named identifier)
            Just (AGlobal (AnId identifier)) -> Just (named identifier)
            Just (AGlobal (AConLike (RealDataCon constructor))) -> Just (nameOf constructor, constructorType constructor)
            _ -> Nothing

{- | What the plugin knows of a hole: its type, the local variables (the
innermost first), the candidates of GHC's hole fits, the clause of the
definition that holds the hole (the definition's name and the patterns of
its arguments), and the source names of the variables by their uniques.
See Note [Tidied holes].
-}
data Context = Context
    { contextGoal :: Type
    , contextLocals :: [(Text, Type)]
    , contextGlobals :: [(Text, Type)]
    , contextClause :: Maybe (Text, [LPat GhcRn])
    , contextNames :: Map.Map Word64 Text
    }

{- Note [Tidied holes]
~~~~~~~~~~~~~~~~~~~~~~
GHC tidies the type of a hole before it calls the plugin: a variable whose
name another variable of the message also has gets a new name, so that the
m of plusZeroR m = _ can be m1 in the hole's type. The local variables are
not tidied. Tidying keeps the uniques, so the plugin names each variable of
the goal by the source name of the local variable or type variable with the
same unique.
-}

{- Note [A hole as a problem]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The fork writes the functions of a module that have checked equations as
closed type families: the family T:plus has the equations of plus. A hole's
type is in the terms of these families, and the plugin translates it to a
problem of Data.CFTA.Gen.Synthesis.Dependent:

\* The goal is the hole's type. A local variable of the hole is in the
  term-variable form TermVarTy, and a type variable of an index (the n of
  Vec a n) is a TyVarTy. Both are index variables. A promoted constructor is
  a constructor of an index term, and a family is a call of the function of
  the family (T:plus is plus).

\* The equations are the branches of the axioms of the families that the
  types reach, and the schemes are the kinds of these families and the
  types of the promoted constructors. A family with a branch that does not
  translate has no equations, so that the search keeps its calls closed.

\* A local variable of an equality type (as the ih of a step case) is a
  hypothesis. The other local variables are the scope.

\* The components are GHC's candidates whose types translate and whose
  results matter for the goal: an equality, or the type constructor of the
  goal. The definition that holds the hole is not a component.

\* The clause of the definition gives the induction hypothesis: the
  arguments are the clause's patterns as index terms. A clause with a
  pattern that does not translate has no induction hypothesis.

Invisible arguments (the kind of :~:, the element type of size) do not
translate: the search finds them again by unification.
-}

-- | The problem of a hole, or 'Nothing' when the goal does not translate. See Note [A hole as a problem].
holeProblem :: Context -> Maybe Problem
holeProblem context = do
    goal <- typeOf named (contextGoal context)
    let enclosing = fst <$> contextClause context
        locals = [(name, typ') | (name, typ) <- contextLocals context, Just name /= enclosing, Just typ' <- [typeOf nameOf typ]]
        hypotheses = [(name, typ) | (name, typ@(Dependent.TCon ":~:" _)) <- locals]
        scope = Map.fromList [(name, typ) | (name, typ) <- locals, not (isEquality typ)]
        components =
            [ component
            | (name, typ) <- contextGlobals context
            , Just name /= enclosing
            , name `notElem` map fst (contextLocals context)
            , Just component <- [componentOf name typ]
            , relevant goal (componentResult component)
            , not (combinator (componentResult component))
            ]
        definition = do
            (name, patterns) <- contextClause context
            typ <- lookup name (contextLocals context) <|> lookup name (contextGlobals context)
            component <- componentOf name typ
            arguments <- traverse patternIndex patterns
            guard (length arguments == length (componentParameters component))
            pure (Induction component arguments)
        sources =
            contextGoal context
                : map snd (contextLocals context)
                    <> [typ | (name, typ) <- contextGlobals context, name `elem` map componentName components]
        constructors = reachable (concatMap (nonDetEltsUniqSet . tyConsOfType) sources)
    pure
        Problem
            { problemEquations = Map.fromList (mapMaybe equationsOf constructors)
            , problemSchemes = Map.fromList (mapMaybe schemeOf constructors)
            , problemDatatypes =
                Map.fromList
                    [(nameOf constructor, map nameOf (tyConDataCons constructor)) | constructor <- constructors, isDatatype constructor]
            , problemScope = scope
            , problemComponents = components
            , problemHypotheses = hypotheses
            , problemInduction = definition
            , problemGoal = goal
            }
  where
    isEquality typ = case typ of
        Dependent.TCon ":~:" _ -> True
        _ -> False
    named variable = Map.findWithDefault (nameOf variable) (getKey (getUnique variable)) (contextNames context)
    relevant goal result = case (result, goal) of
        (Dependent.TCon ":~:" _, _) -> True
        (Dependent.TCon name _, Dependent.TCon name' _) -> name == name'
        _ -> False
    -- An equality of two variables, as of Refl, sym, and trans: the search
    -- has these steps itself.
    combinator result = case result of
        Dependent.TCon ":~:" [Dependent.TIndex (IVar _), Dependent.TIndex (IVar _)] -> True
        _ -> False

-- | Whether a type constructor is a data type of values: not a class, a family, or a promoted constructor.
isDatatype :: TyCon -> Bool
isDatatype constructor = isAlgTyCon constructor && not (isClassTyCon constructor) && null (isPromotedDataCon_maybe constructor)

{- | The type constructors that some type constructors reach, with them: the
families through their kinds and their equations, the data types through the
types of their constructors, and the promoted constructors through their
types.
-}
reachable :: [TyCon] -> [TyCon]
reachable = go Set.empty
  where
    go _ [] = []
    go seen (constructor : rest)
        | nameOf' constructor `Set.member` seen = go seen rest
        | otherwise = constructor : go (Set.insert (nameOf' constructor) seen) (next constructor <> rest)
    nameOf' constructor = getOccString constructor
    next constructor =
        [dataConTyCon dataCon | Just dataCon <- [isPromotedDataCon_maybe constructor]]
            <> concatMap
                (nonDetEltsUniqSet . tyConsOfType)
                ( map (varType . binderVar) (tyConBinders constructor)
                    <> [tyConResKind constructor]
                    <> concat [cab_lhs branch <> [cab_rhs branch] | branch <- branches constructor]
                    <> [constructorType dataCon | Just dataCon <- [isPromotedDataCon_maybe constructor]]
                    <> [constructorType dataCon | isDatatype constructor, dataCon <- tyConDataCons constructor]
                )

-- | The branches of the axiom of a closed family.
branches :: TyCon -> [CoAxBranch]
branches constructor = case famTyConFlav_maybe constructor of
    Just (ClosedTypeFamilyTyCon closed) | Just axiom <- closedTyFamCoAxiom_maybe closed -> fromBranches (coAxiomBranches axiom)
    _ -> []

-- | The equations of a closed family, by the name of its function. See Note [A hole as a problem].
equationsOf :: TyCon -> Maybe (Text, [Equation])
equationsOf constructor = do
    guard (isFamilyTyCon constructor)
    equations <- traverse equation (branches constructor)
    guard (not (null equations))
    pure (functionName constructor, equations)
  where
    equation branch =
        Equation
            <$> traverse patternOf (filterOutInvisibleTypes constructor (cab_lhs branch))
            <*> indexOf nameOf (cab_rhs branch)

-- | The scheme of a family (by the name of its function) or of a promoted constructor.
schemeOf :: TyCon -> Maybe (Text, Scheme)
schemeOf constructor
    | Just dataCon <- isPromotedDataCon_maybe constructor = do
        component <- componentOf (nameOf dataCon) (constructorType dataCon)
        pure (componentName component, schemeOfComponent component)
    | isFamilyTyCon constructor = do
        let (invisible, visible) = foldr split ([], []) (tyConBinders constructor)
            split binder (is, vs)
                | isVisibleTyConBinder binder = (is, binder : vs)
                | otherwise = (binder : is, vs)
        arguments <- traverse (typeOf nameOf . varType . binderVar) visible
        result <- typeOf nameOf (tyConResKind constructor)
        pure (functionName constructor, Scheme (map (nameOf . binderVar) invisible) arguments result)
    | otherwise = Nothing
  where
    schemeOfComponent component =
        Scheme
            (componentTypeVariables component)
            [typ | parameter <- componentParameters component, let typ = parameterType parameter]
            (componentResult component)
    parameterType parameter = case parameter of
        Foreach _ typ -> typ
        Argument typ -> typ

{- | A component of a type: its type variables, its parameters (a retained
@foreach@ binder or an ordinary argument), and its result. 'Nothing' for a
type with a context or with a forall after an argument.
-}
componentOf :: Text -> Type -> Maybe Component
componentOf name typ = do
    let (variables, body) = forAlls typ
    (parameters, result) <- parametersOf body
    Component name (map nameOf variables) parameters <$> typeOf nameOf result
  where
    forAlls t = case t of
        ForAllTy _ (Bndr variable _) body -> let (variables, body') = forAlls body in (variable : variables, body')
        _ -> ([], t)
    parametersOf t
        | Just t' <- coreView t = parametersOf t'
    parametersOf t = case t of
        DepFunTy _ binder body -> do
            typ' <- typeOf nameOf (varType binder)
            (parameters, result) <- parametersOf body
            pure (Foreach (nameOf binder) typ' : parameters, result)
        FunTy{ft_af = flag, ft_arg = argument, ft_res = result}
            | isVisibleFunArg flag -> do
                typ' <- typeOf nameOf argument
                (parameters, result') <- parametersOf result
                pure (Argument typ' : parameters, result')
            | otherwise -> Nothing
        ForAllTy{} -> Nothing
        _ -> Just ([], t)

{- | A GHC type as a type of the search, with the names of its variables
from the given function. See Note [A hole as a problem].
-}
typeOf :: (Var -> Text) -> Type -> Maybe Dependent.Type
typeOf named typ
    | Just typ' <- coreView typ = typeOf named typ'
typeOf named typ = case typ of
    TyVarTy variable
        | isType variable -> Just (Dependent.TVar (named variable))
        | otherwise -> Dependent.TIndex <$> indexOf named typ
    TyConApp constructor arguments
        | isAlgTyCon constructor && null (isPromotedDataCon_maybe constructor) ->
            Dependent.TCon (nameOf constructor) <$> traverse argument (filterOutInvisibleTypes constructor arguments)
    FunTy{ft_af = flag, ft_arg = argument', ft_res = result}
        | isVisibleFunArg flag -> (\a r -> Dependent.TCon "->" [a, r]) <$> typeOf named argument' <*> typeOf named result
    _ -> Dependent.TIndex <$> indexOf named typ
  where
    isType variable = typeKind (TyVarTy variable) `eqType` liftedTypeKind
    argument a
        | typeKind a `eqType` liftedTypeKind = typeOf named a
        | otherwise = Dependent.TIndex <$> indexOf named a

-- | A GHC type as an index term. See Note [A hole as a problem].
indexOf :: (Var -> Text) -> Type -> Maybe Index
indexOf named typ
    | Just typ' <- coreView typ = indexOf named typ'
indexOf named typ = case typ of
    TermVarTy identifier -> Just (IVar (named identifier))
    TyVarTy variable -> Just (IVar (named variable))
    TyConApp constructor arguments
        | Just dataCon <- isPromotedDataCon_maybe constructor ->
            ICon (nameOf dataCon) <$> traverse (indexOf named) (filterOutInvisibleTypes constructor arguments)
        | isFamilyTyCon constructor ->
            ICall (functionName constructor) <$> traverse (indexOf named) (filterOutInvisibleTypes constructor arguments)
    _ -> Nothing

-- | The variables of a type: type variables, term variables, and binders.
variablesOf :: Type -> [Var]
variablesOf typ = case typ of
    TyVarTy variable -> [variable]
    TermVarTy identifier -> [identifier]
    TermAppTy function argument -> function : variablesOf argument
    DepFunTy _ binder body -> binder : variablesOf (varType binder) <> variablesOf body
    ForAllTy _ (Bndr variable _) body -> variable : variablesOf body
    TyConApp _ arguments -> concatMap variablesOf arguments
    AppTy function argument -> variablesOf function <> variablesOf argument
    FunTy{ft_arg = argument, ft_res = result} -> variablesOf argument <> variablesOf result
    CastTy inner _ -> variablesOf inner
    _ -> []

-- | A pattern of an equation of a family.
patternOf :: Type -> Maybe Pattern
patternOf typ
    | Just typ' <- coreView typ = patternOf typ'
patternOf typ = case typ of
    TyVarTy variable -> Just (PVar (nameOf variable))
    TyConApp constructor arguments
        | Just dataCon <- isPromotedDataCon_maybe constructor ->
            PCon (nameOf dataCon) <$> traverse patternOf (filterOutInvisibleTypes constructor arguments)
    _ -> Nothing

-- | A pattern of a clause as an index term: a variable, or a constructor of patterns.
patternIndex :: LPat GhcRn -> Maybe Index
patternIndex pattern = case unLoc pattern of
    VarPat _ variable -> Just (IVar (nameOf (unLoc variable)))
    ParPat _ inner -> patternIndex inner
    BangPat _ inner -> patternIndex inner
    ConPat{pat_con = constructor, pat_args = arguments} ->
        ICon (nameOf (unLoc constructor)) <$> case arguments of
            PrefixCon _ fields -> traverse patternIndex fields
            InfixCon _ left right -> traverse patternIndex [left, right]
            _ -> Nothing
    _ -> Nothing

-- | The name of the function of a family: @plus@ for @T:plus@.
functionName :: TyCon -> Text
functionName constructor =
    let name = getOccString constructor
     in Text.pack (if "T:" `isPrefixOf` name then drop 2 name else name)

-- | The name of a thing as the source writes it, without its unique.
nameOf :: (NamedThing a) => a -> Text
nameOf = Text.pack . getOccString

{- | The variables of the goal that are variables of the clause's patterns,
named as in the patterns. See Note [Variable patterns of retained binders].
-}
aliases :: Type -> [Id] -> [Name] -> [Id]
aliases goal bound patterns =
    [ setIdName variable (tidyNameOcc (idName variable) (getOccName pattern))
    | variable <- nubBy ((==) `on` key) [variable | variable <- variablesOf goal, isId variable, key variable `notElem` known]
    , [pattern] <- [[pattern | pattern <- patterns, key pattern `notElem` known, nameOf pattern == base (nameOf variable)]]
    ]
  where
    key :: (Uniquable a) => a -> Word64
    key = getKey . getUnique
    -- The variables of the binder stack, and the variables of the patterns
    -- that the goal has by their uniques.
    known = map key bound <> [key pattern | pattern <- patterns, key pattern `elem` map key (variablesOf goal)]
    base name = case Text.dropWhileEnd isDigit name of
        "" -> name
        stripped -> stripped

{- Note [Variable patterns of retained binders]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
In a clause such as plusComm m (Succ k) = _, the fork does not put the
variable m of a variable pattern on a foreach argument in the binder stack
of the hole, and the hole's type has a copy of the binder with another
unique (and, after tidying, another name: m2). A variable of a constructor
pattern (the k) is in the binder stack. So the plugin takes a variable of
the goal that is not in the binder stack for the variable of the pattern
whose name is its name without the digits of tidying, when only one pattern
has that name, and gives the variable the name of the pattern. The renamer
then finds it for an m of a candidate, and the search has it in the scope.
-}

-- | The variables that the patterns of a clause bind.
patternVariables :: LPat GhcRn -> [Name]
patternVariables pattern = case unLoc pattern of
    VarPat _ variable -> [unLoc variable]
    ParPat _ inner -> patternVariables inner
    BangPat _ inner -> patternVariables inner
    ConPat{pat_args = arguments} -> case arguments of
        PrefixCon _ fields -> concatMap patternVariables fields
        InfixCon _ left right -> patternVariables left <> patternVariables right
        _ -> []
    _ -> []
