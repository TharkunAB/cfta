{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

{- | A typed-hole plugin for the Dependent Haskell fork of GHC: proofs and
programs for holes with dependent types, from the proof search of
"Data.CFTA.Gen.Synthesis.Dependent".

> {-# OPTIONS_GHC -fplugin=Data.CFTA.GHC.Dependent #-}

The plugin goes in the pragma of the module with the holes, and not on the
command line: with a plugin, the fork turns off the source tables of the
modules that it compiles, and a module can then fail to typecheck (entry 6
of pita-notes.md in the fork's checkout). Compile the modules at -O0, as
cfta-ghc/test/dependent/check.sh does, and not with -fno-code: with
-fno-code, the interface of an imported module holds fewer checked
equations (entry 12).

For each hole, the plugin translates the hole to a problem of the proof
search (see Note [A hole as a problem]), and gives the search's candidates
as fits before GHC's own fits. A hole that does not translate gets GHC's
fits only.

> -fplugin-opt=Data.CFTA.GHC.Dependent:fits=6    the number of fits
> -fplugin-opt=Data.CFTA.GHC.Dependent:debug     print each hole's problem
> -fplugin-opt=Data.CFTA.GHC.Dependent:try=TEXT  check TEXT at each hole, and print the result

The module builds only with the GHC 10.1 of the fork.
-}
module Data.CFTA.GHC.Dependent (
    plugin,

    -- * The translation of GHC's types, for "Data.CFTA.GHC.Relations"
    componentOf,
    equationsOf,
    branches,
    reachableBy,
    isDatatype,
    nameOf,
    functionName,
) where

import Control.Applicative ((<|>))
import Control.Exception (SomeException, try)
import Control.Monad (forM_, guard, unless, when)
import Control.Monad.IO.Class (liftIO)
import Data.Bifunctor (first)
import Data.Char (isAlphaNum, isDigit)
import Data.Containers.ListUtils (nubOrd)
import Data.Data (Data, Typeable, cast, gmapQ)
import Data.Function (on)
import Data.List (isPrefixOf, nubBy)
import qualified Data.Map.Strict as Map
import Data.Maybe (catMaybes, fromMaybe, isNothing, listToMaybe, mapMaybe, maybeToList)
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
    lambda,
 )
import qualified Data.CFTA.Gen.Synthesis.Dependent as Dependent
import GHC.Core.Coercion.Axiom (
    CoAxBranch (..),
    Role (Nominal),
    closedTyFamCoAxiom_maybe,
    coAxiomBranches,
    fromBranches,
 )
import GHC.Core.ConLike (ConLike (RealDataCon))
import GHC.Core.DataCon (dataConTyCon)
import GHC.Core.FamInstEnv (normaliseType)
import GHC.Core.Predicate (EqRel (NomEq), Pred (ClassPred, EqPred), classifyPredType, isEqualityClass)
import GHC.Core.Reduction (reductionReducedType)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Rep (Type (..))
import GHC.Core.TyCon (
    FamTyConFlav (ClosedTypeFamilyTyCon),
    TyCon,
    famTyConFlav_maybe,
    isAbstractTyCon,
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
import GHC.Hs (
    GhcRn,
    HsBindLR (FunBind, fun_id, fun_matches),
    HsConDetails (InfixCon, PrefixCon),
    HsExpr (HsApp, HsAppType, HsCase, HsHole, HsPar, HsVar),
    HsGroup (hs_valds),
    HsMatchContext (CaseAlt, FunRhs, mc_fun),
    HsValBinds,
    LHsExpr,
    LPat,
    Match (..),
    MatchGroup (mg_alts),
    Pat (..),
 )
import GHC.Parser.Annotation (locA)
import GHC.Plugins (CommandLineOption, Plugin (..), defaultPlugin, keepRenamedSource, purePlugin)
import GHC.Rename.Expr (rnLExpr)
import GHC.Tc.Errors.Hole.FitTypes (
    HoleFit (RawHoleFit, TcHoleFit),
    HoleFitCandidate (..),
    TcHoleFit (hfName, hfRefLvl),
    TypedHole (..),
 )
import GHC.Tc.Errors.Hole.Plugin (HoleFitPlugin (..), HoleFitPluginR (..))
import GHC.Tc.Errors.Types (TcRnMessage)
import GHC.Tc.Gen.Expr (tcCheckMonoExpr)
import GHC.Tc.Instance.Family (tcGetFamInstEnvs)
import GHC.Tc.Solver (simplifyTopWanteds)
import GHC.Tc.Solver.Monad (runTcS)
import GHC.Tc.Types (TcGblEnv (tcg_dus, tcg_rn_decls), TcTyThing (AGlobal, ATcId, tct_id))
import GHC.Tc.Types.BasicTypes (TcBinder (TcIdBndr))
import GHC.Tc.Types.Constraint (
    Hole (..),
    ImplicStatus (IC_Unsolved),
    Implication (..),
    addSimples,
    isSolvedWC,
    mkImplicWC,
    mkNonCanonical,
 )
import GHC.Tc.Types.CtLoc (ctLocEnv, ctl_bndrs, ctl_ctxt)
import GHC.Tc.Types.ErrCtxt (HsCtxt (ExprCtxt, MatchInCtxt), UserTypeCtxt (FunSigCtxt))
import GHC.Tc.Types.Origin (SkolemInfoAnon (SigSkol))
import GHC.Tc.Utils.Env (tcExtendIdEnv, tcExtendNameTyVarEnv, tcLookup)
import GHC.Tc.Utils.Monad (
    TcM,
    captureConstraints,
    getGblEnv,
    getGlobalRdrEnv,
    getLocalRdrEnv,
    getTcLevel,
    getTopEnv,
    liftZonkM,
    newTcEvBinds,
    newTcRef,
    readTcRef,
    setCtLocM,
    setLocalRdrEnv,
    setTcLevel,
    tcExtendLexicalGivens,
    tryTc,
    writeTcRef,
 )
import GHC.Tc.Utils.TcMType (cloneWantedCtEv)
import GHC.Tc.Zonk.TcType (zonkTcType)
import GHC.Types.Basic (TopLevelFlag (TopLevel))
import GHC.Types.Error (
    Diagnostic (diagnosticMessage),
    MsgEnvelope (errMsgDiagnostic),
    defaultDiagnosticOpts,
    errorsFound,
    getErrorMessages,
    getMessages,
 )
import GHC.Types.Id (Id, idName, idType, setIdName)
import GHC.Types.Name (Name, NamedThing, getOccName, getOccString, tidyNameOcc)
import GHC.Types.Name.Reader (extendLocalRdrEnvList, globalRdrEnvElts, greName, minusLocalRdrEnvList, unLocWithUserRdr)
import GHC.Types.Name.Set (
    DefUses,
    NameSet,
    elemNameSet,
    intersectsNameSet,
    isEmptyNameSet,
    minusNameSet,
    mkNameSet,
    nameSetElemsStable,
    unionNameSet,
    unionNameSets,
    unitNameSet,
 )
import GHC.Types.SrcLoc (RealSrcSpan, getLoc, srcSpanToRealSrcSpan, unLoc)
import GHC.Types.TyThing (TyThing (AConLike, AnId))
import GHC.Types.Unique (Uniquable, getKey, getUnique)
import GHC.Types.Unique.Set (nonDetEltsUniqSet)
import GHC.Types.Var (
    Var,
    VarBndr (Bndr),
    binderVar,
    isCoVar,
    isId,
    isSpecifiedForAllTyFlag,
    isVisibleForAllTyFlag,
    isVisibleFunArg,
    varType,
 )
import GHC.Utils.Error (formatBulleted)
import GHC.Utils.Outputable (
    PprStyle (PprDump),
    SDoc,
    dcolon,
    defaultUserStyle,
    neverQualify,
    ppr,
    showPprUnsafe,
    showSDocUnsafe,
    text,
    vcat,
    withPprStyle,
    ($$),
    (<+>),
 )

-- | The plugin: proof search for typed holes.
plugin :: Plugin
plugin =
    defaultPlugin
        { holeFitPlugin = fmap holeFits . readOptions
        , -- The source of the module's definitions, for the calls of a cycle:
          -- see Note [Mutual recursion] in Data.CFTA.Gen.Synthesis.Dependent.
          renamedResultAction = keepRenamedSource
        , pluginRecompile = purePlugin
        }

-- | The options of the plugin: the number of fits, whether to print each hole's problem, and texts to check at each hole.
data Options = Options
    { optionFits :: Int
    , optionDebug :: Bool
    , optionTries :: [Text]
    }

-- | The options from the command line: @fits=N@ (six by default) and @debug@.
readOptions :: [CommandLineOption] -> Maybe Options
readOptions = foldl (\options option -> options >>= set option) (Just (Options 6 False []))
  where
    set option options = case break (== '=') option of
        ("fits", '=' : value) -> (\count -> options{optionFits = count}) <$> readMaybe value
        ("debug", "") -> Just options{optionDebug = True}
        ("try", '=' : text') -> Just options{optionTries = optionTries options <> [Text.pack text']}
        _ -> Nothing

{- | The plugin with some options. GHC gives the candidates of a hole once,
before its fits, and the plugin keeps them, and the proofs once it has them.
GHC gives the fits of a hole twice: the valid fits, and the refinement fits,
which GHC computes by default for Dependent Haskell. The proofs go before the
valid fits only, so a list with a refinement fit stays as it is. A list
without fits can be either one. A fit of GHC that writes a proof as an
expression with its type, as @plusZeroR m :: plus m 'Zero :~: m@, goes, and
so does a fit of GHC of an identifier alone that is also a proof.
-}
holeFits :: Options -> HoleFitPluginR
holeFits options =
    HoleFitPluginR
        { hfPluginInit = newTcRef ([], Nothing)
        , hfPluginRun = \reference ->
            HoleFitPlugin
                { candPlugin = \_ candidates -> candidates <$ writeTcRef reference (candidates, Nothing)
                , fitPlugin = \hole fits ->
                    if any refinement fits
                        then pure fits
                        else do
                            (candidates, known) <- readTcRef reference
                            found <- maybe (proofs options candidates hole) pure known
                            writeTcRef reference (candidates, Just found)
                            pure ([RawHoleFit (text (Text.unpack fit)) | fit <- found] <> filter (not . repeats found) fits)
                }
        , hfPluginStop = const (pure ())
        }
  where
    refinement fit = case fit of
        TcHoleFit found -> hfRefLvl found > 0
        RawHoleFit _ -> False
    repeats found fit = case fit of
        RawHoleFit document ->
            spaced (fst (Text.breakOn "::" (Text.pack (showSDocUnsafe (withPprStyle defaultUserStyle document)))))
                `elem` map spaced found
        -- A fit of an identifier, as Token for the hole of a Token, or
        -- lengthAppend @a for the plugin's lengthAppend.
        TcHoleFit found' -> hfRefLvl found' == 0 && nameOf (hfName found') `elem` found
    spaced = Text.unwords . Text.words

{- | The proofs of a hole: at most the given number, each one that GHC
accepts (see Note [Checking candidates]). The case splits come only when the
search finds no proof without one, because a lemma that proves the goal also
proves each branch.
-}

{- Note [Numerals of a Peano type]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The fork writes a numeral at a Peano type of a signature, as the 1 of

    foldrTimesSeed :: foreach (xs :: List Nat) -> foreach (z :: Nat)
                   -> foldr times z xs :~: times (foldr times 1 xs) z

as NaturalLiteral Nat 1, a synonym of the family application FromNatural Nat
1, and an instance of the family gives its value (Note [Registered type
numerals] in GHC.Tc.Gen.HsType). The hole's type has the value Succ Zero,
but the type of the definition, of a lemma, or of a local variable has the
application, which does not translate, so the hole had no induction
hypothesis. The plugin normalises a type with such an application with the
family instances.
-}

proofs :: Options -> [HoleFitCandidate] -> TypedHole -> TcM [Text]
proofs options candidates hole = case th_hole hole of
    Nothing -> pure []
    Just hole' -> do
        goal <- liftZonkM (zonkTcType (hole_ty hole'))
        let environment = ctLocEnv (hole_loc hole')
            enclosing = listToMaybe [found | MatchInCtxt match <- ctl_ctxt environment, Just found <- [clause match]]
            bound = [identifier | TcIdBndr identifier _ <- ctl_bndrs environment]
            topLevel = [nameOf identifier | TcIdBndr identifier TopLevel <- ctl_bndrs environment]
            identifiers = bound <> aliases goal bound (maybe [] (concatMap patternVariables . snd) enclosing)
            givens = [varType given | implication <- th_implics hole, given <- ic_given implication]
        -- See Note [Numerals of a Peano type].
        instances <- tcGetFamInstEnvs
        let numerals typ
                | any ((`elem` ["FromNatural", "NaturalLiteral"]) . nameOf) (nonDetEltsUniqSet (tyConsOfType typ)) =
                    reductionReducedType (normaliseType instances Nominal typ)
                | otherwise = typ
        locals <- map (fmap numerals) <$> traverse zonked identifiers
        groups <- tcg_dus <$> getGblEnv
        let function = listToMaybe [unLoc name | MatchInCtxt match <- ctl_ctxt environment, FunRhs{mc_fun = name} <- [m_ctxt match]]
            -- The definitions that use the definition of the hole, without it:
            -- the induction hypothesis needs its type.
            cycle = maybe mempty (users groups) function
            circular = Set.fromList [nameOf user | Just name <- [function], user <- nameSetElemsStable cycle, user /= name]
        -- See Note [Candidates of a hole of a type variable].
        everything <- getGlobalRdrEnv
        let given = mkNameSet (map candidateName candidates)
            missing = [GreHFCand element | element <- globalRdrEnvElts everything, not (greName element `elemNameSet` given)]
        typed <- map (fmap numerals) . catMaybes <$> traverse lookupCandidate (candidates <> missing)
        renamed <- tcg_rn_decls <$> getGblEnv
        let globals = filter ((`Set.notMember` circular) . fst) typed
            -- See Note [Writing a proof as a term] in Data.CFTA.Gen.Synthesis.Dependent.
            limits = defaultLimits{Dependent.limitVisibleCong = any (visibleFirst . snd) [candidate | candidate@("cong", _) <- typed]}
            -- The definitions of the cycle whose calls are known. See Note
            -- [Mutual recursion] in Data.CFTA.Gen.Synthesis.Dependent.
            mutual =
                [ (nameOf user, sites)
                | Just name <- [function]
                , Just group <- [renamed]
                , user <- nameSetElemsStable cycle
                , user /= name
                , Just sites <- [mutualCalls (hs_valds group) cycle name user]
                ]
        let names =
                distinctNames (identifiers <> concatMap (variablesOf . snd) locals <> variablesOf goal <> concatMap variablesOf givens)
            context =
                Context
                    { contextGoal = goal
                    , contextLocals = locals
                    , contextGlobals = globals
                    , contextClause = enclosing
                    , contextNames = names
                    , contextGivens = givens
                    , contextTopLevel = topLevel
                    , contextMutual = [(name, typ, sites) | (name, typ) <- typed, Just sites <- [lookup name mutual]]
                    , contextLambda = []
                    , contextMatches = Map.fromList (caseRefinements (ctl_ctxt environment))
                    , contextSignature =
                        listToMaybe
                            [ signature
                            | implication <- th_implics hole
                            , SigSkol (FunSigCtxt name _) signature _ <- [ic_info implication]
                            , Just (nameOf name) == fmap nameOf function
                            ]
                    }
            problem = holeProblem context
            -- See Note [Lambda goals].
            (binders, body) = lambdaBinders goal
            taken = Set.fromList (Map.elems names <> map fst typed <> map fst locals)
            lambdaNames = binderNames names taken (map fst binders)
            lambdaProblem = do
                guard (not (null binders))
                holeProblem
                    context
                        { contextGoal = body
                        , contextLocals = reverse (zip lambdaNames (map snd binders)) <> locals
                        , contextLambda = lambdaNames
                        }
        when (optionDebug options) . liftIO . hPutStrLn stderr $ case problem of
            Nothing -> "PiTA: the goal does not translate: " <> showPprUnsafe goal
            Just problem' ->
                let found = Dependent.search limits problem'
                 in show problem' <> "\nPiTA: " <> show (Dependent.searchStates found) <> " states"
        -- The local variables and the definition whose types do not translate.
        when (optionDebug options) . liftIO $
            mapM_
                ( \(name, typ) ->
                    hPutStrLn
                        stderr
                        ("PiTA: the type does not translate: " <> Text.unpack name <> " :: " <> unwords (words (showPprUnsafe typ)))
                )
                ( [local | local@(_, typ) <- locals, isNothing (typeOf nameOf typ), isNothing (componentOf "" typ)]
                    <> [ (name, typ)
                       | Just problem' <- [problem]
                       , isNothing (problemInduction problem')
                       , Just (name, _) <- [contextClause context]
                       , Just typ <- [lookup name (contextGlobals context) <|> lookup name locals]
                       ]
                )
        forM_ lambdaProblem $ \problem' ->
            when (optionDebug options) . liftIO . hPutStrLn stderr $
                "PiTA: the body of \\" <> Text.unpack (Text.unwords lambdaNames) <> ": " <> show problem'
        unless (null (optionTries options)) $ do
            types <- traverse (\identifier -> (,) identifier <$> liftZonkM (zonkTcType (idType identifier))) identifiers
            liftIO . hPutStrLn stderr . showSDocUnsafe . withPprStyle (PprDump neverQualify) $
                vcat [ppr identifier <+> dcolon <+> ppr typ | (identifier, typ) <- types]
                    $$ text "goal"
                    <+> ppr goal
        forM_ (optionTries options) $ \text' -> do
            reason <-
                rejection
                    hole
                    function
                    [identifier | identifier <- identifiers, Just (nameOf identifier) /= fmap nameOf function]
                    goal
                    text'
            liftIO . hPutStrLn stderr $ "PiTA: try " <> Text.unpack text' <> ": " <> fromMaybe "accepted" reason
        -- The definition of the hole is not a local variable of the
        -- check: a recursive call has its polymorphic type from the
        -- signature, and the binder stack has its monomorphic one,
        -- with another unique.
        let terms = [identifier | identifier <- identifiers, Just (nameOf identifier) /= fmap nameOf function]
            fitsOf wrap problem' =
                firstAccepted (optionFits options) (logged function terms goal) . nubOrd . map wrap $
                    case Dependent.candidates limits problem' of
                        [] -> Dependent.splits limits problem'
                        direct -> direct
        direct <- maybe (pure []) (fitsOf (heterogeneous goal)) problem
        lambdas <-
            if null direct
                then maybe (pure []) (fitsOf (lambda lambdaNames . heterogeneous body)) lambdaProblem
                else pure direct
        -- The search has no rule for a literal, as the 0 of natToInt Zero = 0.
        if null lambdas
            then firstAccepted (optionFits options) (logged function terms goal) (literals goal)
            else pure lambdas
  where
    literals typ = case typ of
        TyConApp constructor [] | nameOf constructor `elem` ["Int", "Integer", "Natural", "Word"] -> ["0"]
        _ -> []
    -- See Note [Heterogeneous equality].
    heterogeneous typ text' = case typ of
        TyConApp constructor _
            | nameOf constructor == ":~~:" ->
                Text.concat
                    [if word == "Refl" then "HRefl" else word | word <- Text.groupBy (\x y -> identifier x == identifier y) text']
        _ -> text'
    identifier character = isAlphaNum character || character `elem` ("_'" :: String)
    logged function identifiers goal text' = do
        reason <- rejection hole function identifiers goal text'
        case reason of
            Just why
                | optionDebug options ->
                    liftIO (hPutStrLn stderr ("PiTA: GHC rejects " <> Text.unpack text' <> ": " <> unwords (words why)))
            _ -> pure ()
        pure (null reason)
    zonked identifier = (,) (nameOf identifier) <$> liftZonkM (zonkTcType (idType identifier))
    -- Whether the first visible binder of a type is a required type
    -- argument, as the f of PLFH's cong :: forall (f :: a -> b) -> ...
    visibleFirst typ = case typ of
        ForAllTy _ (Bndr _ flag) body
            | isVisibleForAllTyFlag flag -> True
            | otherwise -> visibleFirst body
        _ -> False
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

{- | The calls of the hole's definition in the body of another definition of
its cycle, for a Dependent.Mutual: for each argument of each call, the
position of the definition's parameter that the argument is, and whether it
is a field of that parameter (a variable under a constructor of a pattern
of the parameter, or of an alternative of a case on it). Nothing when the
body names another definition of the cycle, names the hole's definition
other than at the head of a call, or calls the definition itself, in any
clause, with an argument that is not its parameter or a field of it at a
position that a call of the hole's definition takes in some clause. See Note
[Mutual recursion] in Data.CFTA.Gen.Synthesis.Dependent.
-}
mutualCalls :: HsValBinds GhcRn -> NameSet -> Name -> Name -> Maybe [[Maybe (Int, Bool)]]
mutualCalls binds cycle hole definition = do
    matches <-
        listToMaybe
            [ unLoc (mg_alts (fun_matches bind))
            | bind@FunBind{} <- universe binds :: [HsBindLR GhcRn GhcRn]
            , unLoc (fun_id bind) == definition
            ]
    clauses <- traverse (matchCalls . unLoc) matches
    let calls = concatMap fst clauses
        -- The positions that a call of the hole's definition takes, in any
        -- clause: each call of the definition itself must keep them.
        positions = nubOrd [position | call <- calls, Just (position, _) <- call]
    guard (not (null calls))
    guard
        ( and
            [ fmap fst (size sizes =<< listToMaybe (drop position arguments)) == Just position
            | (_, selfCalls) <- clauses
            , (sizes, arguments) <- selfCalls
            , position <- positions
            ]
        )
    pure calls
  where
    -- The calls of the hole's definition in a clause, and the calls of the
    -- definition itself with the sizes of the clause's variables.
    matchCalls ::
        Match GhcRn (LHsExpr GhcRn) -> Maybe ([[Maybe (Int, Bool)]], [(Map.Map Name (Int, Bool), [LHsExpr GhcRn])])
    matchCalls match = do
        let parameters = zip [0 ..] (unLoc (m_pats match))
            body = m_grhss match
            sizes =
                grow
                    ( Map.fromList
                        [(name, size') | (position, parameter) <- parameters, (name, size') <- patternSizes (position, False) parameter]
                    )
            -- The variables of the alternatives of a case on a parameter, or
            -- on a field of it.
            grow known =
                let known' =
                        Map.union
                            known
                            ( Map.fromList
                                [ (name, size')
                                | HsCase _ scrutinee group <- universe body :: [HsExpr GhcRn]
                                , Just scrutineeSize <- [size known scrutinee]
                                , alternative <- unLoc (mg_alts group)
                                , pattern <- unLoc (m_pats (unLoc alternative))
                                , (name, size') <- patternSizes scrutineeSize pattern
                                ]
                            )
                 in if Map.size known' == Map.size known then known else grow known'
            -- The calls of the cycle with all their arguments, by the place
            -- of their head.
            spines =
                Map.fromListWith
                    (\new old -> if length (snd new) > length (snd old) then new else old)
                    [ (place, (name, arguments))
                    | expression <- universe body
                    , Just (name, Just place, arguments) <- [spine expression []]
                    , name `elemNameSet` cycle
                    ]
            occurrences = [() | HsVar _ occurrence <- universe body :: [HsExpr GhcRn], unLocWithUserRdr occurrence `elemNameSet` cycle]
            calls = Map.elems spines
        guard (length occurrences == length calls)
        guard (all ((`elem` [hole, definition]) . fst) calls)
        pure
            ( [map (size sizes) arguments | (name, arguments) <- calls, name == hole]
            , [(sizes, arguments) | (name, arguments) <- calls, name == definition]
            )
    -- The sizes of the variables of a pattern of a value of the given size:
    -- a variable at the top has the size of the value, and a variable under
    -- a constructor is a field of it.
    patternSizes :: (Int, Bool) -> LPat GhcRn -> [(Name, (Int, Bool))]
    patternSizes (position, field) pattern = case variableOf pattern of
        Just name -> [(name, (position, field))]
        Nothing -> [(name, (position, True)) | name <- patternVariables pattern]
    -- The head of an application, its place, and its arguments. A head
    -- without a place in the source is not a call that the analysis knows.
    spine :: HsExpr GhcRn -> [LHsExpr GhcRn] -> Maybe (Name, Maybe RealSrcSpan, [LHsExpr GhcRn])
    spine expression arguments = case expression of
        HsVar _ occurrence -> Just (unLocWithUserRdr occurrence, srcSpanToRealSrcSpan (locA (getLoc occurrence)), arguments)
        HsApp _ function argument -> spine (unLoc function) (argument : arguments)
        HsAppType _ function _ -> spine (unLoc function) arguments
        HsPar _ inner -> spine (unLoc inner) arguments
        _ -> Nothing
    size :: Map.Map Name (Int, Bool) -> LHsExpr GhcRn -> Maybe (Int, Bool)
    size known argument = case unLoc argument of
        HsVar _ occurrence -> Map.lookup (unLocWithUserRdr occurrence) known
        HsPar _ inner -> size known inner
        _ -> Nothing
    variableOf :: LPat GhcRn -> Maybe Name
    variableOf pattern = case unLoc pattern of
        VarPat _ variable -> Just (unLoc variable)
        ParPat _ inner -> variableOf inner
        BangPat _ inner -> variableOf inner
        _ -> Nothing

-- | The values of a type in a syntax tree, in pre-order.
universe :: forall a b. (Data a, Typeable b) => a -> [b]
universe = go
  where
    go :: forall d. (Data d) => d -> [b]
    go value = maybe id (:) (cast value) (concat (gmapQ go value))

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
variables in scope and the definition of the hole by its signature, or
'Nothing' when GHC accepts it. See Note [Checking candidates].
-}
rejection :: TypedHole -> Maybe Name -> [Id] -> Type -> Text -> TcM (Maybe String)
rejection hole function locals goal source = do
    let givens = concatMap ic_given (th_implics hole)
        -- The term variables of the givens, as the fork's own hole fits have them.
        terms = [variable | given <- givens, variable <- variablesOf (varType given), isId variable, not (isCoVar variable)]
        -- tcExtendIdEnv also extends the reader environment, so that a later
        -- variable shadows an earlier one of its name: the local variables
        -- come last, the innermost last. The givens are tidied, so that a
        -- term variable of a given can be a local variable with another name
        -- (n2 for n), and the local variable is the one in scope.
        scope = nubBy ((==) `on` idName) ([term | term <- terms, idName term `notElem` map idName locals] <> reverse locals)
        scoped = [pair | implication <- th_implics hole, SigSkol _ _ pairs <- [ic_info implication], pair <- pairs]
        -- The local environment of the hole: its location, the names of its
        -- local variables and of the variables of the patterns (the innermost
        -- last, so that it shadows an outer one of its name, as the foreach
        -- binder n of the signature in leRefl (Succ n) = _), and the givens
        -- of its implications.
        inHole action = case th_hole hole of
            Nothing -> action
            Just hole' -> do
                -- The reader environment of the hole's location names a
                -- variable of a pattern on a foreach argument by the
                -- renamer's name, which the typechecker's binder does not
                -- have. So the names come from the binder stack. GHC runs
                -- the plugin in the local environment of the hole, which
                -- names the definition of the hole by its monomorphic
                -- binder, so that name goes, and the definition's name
                -- refers to its signature.
                ambient <- getLocalRdrEnv
                let names = minusLocalRdrEnvList ambient (map getOccName (maybeToList function))
                setCtLocM (hole_loc hole') . setLocalRdrEnv (extendLocalRdrEnvList names (map idName (reverse locals))) $
                    -- The type variables of the signatures around the hole
                    -- are in scope, as ScopedTypeVariables has them, so
                    -- that a type application can name them (@(extU r1)).
                    tcExtendNameTyVarEnv scoped (tcExtendIdEnv scope (tcExtendLexicalGivens givens action))
    environment <- getTopEnv
    parsed <- liftIO (try (runHsc environment (hscParseExpr (Text.unpack source))))
    case parsed of
        Left (exception :: SomeException) -> pure (Just (show exception))
        Right expression -> do
            (remaining, messages) <- tryTc . inHole $ do
                (renamed, _) <- rnLExpr expression
                -- A candidate with a hole is no proof: a wildcard of a
                -- pattern (_) has no name, and a name that is not in scope is
                -- a hole too. GHC fills the evidence of a hole only when it
                -- reports the hole, so the check does not typecheck one.
                if not (null [() | HsHole _ <- universe renamed :: [HsExpr GhcRn]])
                    then pure (Left "a hole or a name that is not in scope")
                    else do
                        level <- case th_implics hole of
                            innermost : _ -> pure (ic_tclvl innermost)
                            [] -> getTcLevel
                        (_, wanteds) <- setTcLevel level . captureConstraints $ tcCheckMonoExpr renamed goal
                        relevants <- traverse cloneWantedCtEv (bagToList (th_relevant_cts hole))
                        binds <- newTcEvBinds
                        let wrap constraints implication =
                                mkImplicWC (unitBag implication{ic_wanted = constraints, ic_binds = binds, ic_status = IC_Unsolved})
                            wrapped = foldl wrap (addSimples wanteds (mapBag mkNonCanonical (listToBag relevants))) (th_implics hole)
                        Right . fst <$> runTcS (simplifyTopWanteds wrapped)
            pure $ case remaining of
                _
                    | errorsFound messages ->
                        Just (concatMap (showPprUnsafe . message) (bagToList (getErrorMessages messages)))
                Just (Left reason) -> Just reason
                Just (Right wanteds) | isSolvedWC wanteds -> Nothing
                Just (Right wanteds) -> Just ("unsolved: " <> showPprUnsafe wanteds)
                Nothing -> Just ("the check failed: " <> concatMap (showPprUnsafe . message) (bagToList (getMessages messages)))

-- | The text of an error of the typechecker.
message :: MsgEnvelope TcRnMessage -> SDoc
message = formatBulleted . diagnosticMessage (defaultDiagnosticOpts @TcRnMessage) . errMsgDiagnostic

{- Note [Candidates of a hole of a type variable]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
When the type of a hole is a rigid type variable, as the r of
curryPair k x px = _, GHC gives the plugin only the local candidates
(FastHoles1 in Note [Speeding up valid hole-fits] of GHC.Tc.Errors.Hole):
only a local can have the type r. The search builds terms, and it needs the
globals: k (Pair x px) needs the constructor Pair. So the plugin adds each
name of the global reader environment that GHC does not give (entry 13 of
pita-notes.md). At another hole, GHC gives all the names, and the plugin adds
none.
-}

-- | The name of a candidate of GHC's hole fits.
candidateName :: HoleFitCandidate -> Name
candidateName candidate = case candidate of
    IdHFCand identifier -> idName identifier
    GreHFCand element -> greName element
    NameHFCand name -> name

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
its arguments), the source names of the variables by their uniques (see
Note [Tidied holes]), the givens of the hole's implications (see Note
[Givens of a hole]), the names of the module's top-level definitions
among the local variables, the definitions that call the hole's
definition, with their types and their calls of it (see Note [Mutual
recursion] in Data.CFTA.Gen.Synthesis.Dependent), and the binders of a
lambda around the fits (see Note [Lambda goals]), and the values of the
clause's variables from the enclosing case alternatives (see Note [Retained
matches]), and the signature of the definition, from the implication of its
skolems.
-}
data Context = Context
    { contextGoal :: Type
    , contextLocals :: [(Text, Type)]
    , contextGlobals :: [(Text, Type)]
    , contextClause :: Maybe (Text, [LPat GhcRn])
    , contextNames :: Map.Map Word64 Text
    , contextGivens :: [Type]
    , contextTopLevel :: [Text]
    , contextMutual :: [(Text, Type, [[Maybe (Int, Bool)]])]
    , contextLambda :: [Text]
    , contextMatches :: Map.Map Text Index
    , contextSignature :: Maybe Type
    }

{- Note [Tidied holes]
~~~~~~~~~~~~~~~~~~~~~~
GHC tidies the type of a hole before it calls the plugin: a variable whose
name another variable of the message also has gets a new name, so that the
m of plusZeroR m = _ can be m1 in the hole's type. The local variables are
not tidied. Tidying keeps the uniques, so the plugin names each variable by
its unique: the local variables first, with their source names, then the
variables of their types, of the goal, and of the givens. The search names
its variables by text, and two variables of one name are one variable for
it: the m of a signature and the m of a constructor's field (SleS :: LE m n
-> LE ('Succ m) ('Succ n)). So a variable whose name an earlier variable
has gets a number.
-}

-- | Distinct names for variables, by their uniques. See Note [Tidied holes].
distinctNames :: [Var] -> Map.Map Word64 Text
distinctNames = go Map.empty Set.empty
  where
    go names _ [] = names
    go names taken (variable : rest)
        | key `Map.member` names = go names taken rest
        | otherwise = go (Map.insert key name names) (Set.insert name taken) rest
      where
        key = getKey (getUnique variable)
        base = nameOf variable
        name = fresh (1 :: Int) base
        fresh k candidate
            | candidate `Set.member` taken = fresh (k + 1) (base <> Text.pack (show k))
            | otherwise = candidate

{- Note [Lambda goals]
~~~~~~~~~~~~~~~~~~~~~~~
A hole can have a function type: the hole of lengthReverseLaw = _ has the
type foreach (xs :: [a]) -> size (reverse xs) :~: size xs, and the search
has no type for a foreach binder. When the search of the hole gives no fit
that GHC accepts, the plugin searches again with the visible binders of the
hole's type as local variables, as for the clause lengthReverseLaw xs = _:

\* The goal is the result of the function type.

\* A foreach binder keeps its name, and the result names it. A binder of an
  ordinary function type gets a new name, x, x1, and so on.

\* The binders are arguments of the induction hypothesis after the clause's
  patterns, so that a split on a binder gets the induction hypothesis
  (\m -> case m of { ... plusZero m1 ... }).

A fit of the second search is the body of a lambda of the binders:
\xs -> lengthReverse xs. When the body is an application of names that ends
in the binders, the fit is the application without them (eta reduction),
as lengthReverse. GHC checks the whole fit against the hole's type.

The second search comes only after the first, so that a goal of a function
type that the search has (Not (m :~: n), a negation) keeps its fits.
-}

{- | The visible binders of a function type, with their types, and the
result: a foreach binder has its variable, and the argument of an ordinary
function type has none. See Note [Lambda goals].
-}
lambdaBinders :: Type -> ([(Maybe Var, Type)], Type)
lambdaBinders typ
    | Just typ' <- coreView typ = lambdaBinders typ'
lambdaBinders typ = case typ of
    DepFunTy _ binder body -> first ((Just binder, varType binder) :) (lambdaBinders body)
    FunTy{ft_af = flag, ft_arg = argument, ft_res = result}
        | isVisibleFunArg flag -> first ((Nothing, argument) :) (lambdaBinders result)
    _ -> ([], typ)

{- | The names of the binders of a lambda: a variable has its name of the
hole (see Note [Tidied holes]), and a binder with no variable gets the first
of x, x1, and so on that no other name has.
-}
binderNames :: Map.Map Word64 Text -> Set.Set Text -> [Maybe Var] -> [Text]
binderNames names = go
  where
    go _ [] = []
    go taken (binder : rest) = name : go (Set.insert name taken) rest
      where
        name = case binder of
            Just variable -> Map.findWithDefault (nameOf variable) (getKey (getUnique variable)) names
            Nothing -> fresh (1 :: Int) "x"
        fresh k candidate
            | candidate `Set.member` taken = fresh (k + 1) ("x" <> Text.pack (show k))
            | otherwise = candidate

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
  the family (T:plus is plus). A cast changes only the kind of an index
  term, so the translation removes it.

\* The equations are the branches of the axioms of the families that the
  types reach, and the schemes are the kinds of these families and the
  types of the promoted constructors. A family with a branch that does not
  translate has no equations, so that the search keeps its calls closed.

\* A local variable of an equality type (as the ih of a step case) is a
  hypothesis. The other local variables are the scope. The fork can give a
  hole the top-level definitions of its module as local variables, with
  their polymorphic types (remIrrefl in PLFH's Confluence). Such a type does
  not translate as the type of a local variable, so the definition is a
  component, from GHC's candidates. Another local variable whose type does
  not translate, as a hypothesis eq :: foreach (x :: Fin m) -> r1 x :~: r2
  x or a function g :: foreach (x :: a) -> b x -> c x, is a component too,
  with the hole's names and givens, whatever its result.

\* The components are GHC's candidates whose types translate and whose
  results matter for the goal: an equality, a type constructor in the goal
  (Dec and In of Dec (In x '[])), the type constructor of a type with index
  arguments of a local variable or in an argument type of a local function
  (Sigma of k :: Sigma a p -> r), a data type with no constructors (Void of
  remIrrefl :: RemoveFin c c y -> Void), or a type constructor in a
  parameter of a component with one of these results (One of CanOne :: One
  b -> Can b). A
  constructor of such a type (OneX1 of o :: One 'Nil) tells a split and the
  check for a type with no value which values the variable can have. The definition
  that holds the hole is not a component.

\* The clause of the definition gives the induction hypothesis: the
  arguments are the clause's patterns as index terms. A clause with a
  pattern that does not translate has no induction hypothesis.

Invisible arguments (the kind of :~:, the element type of size) do not
translate: the search finds them again by unification. A class constraint
of a component does not translate either: GHC solves it at the use. A
component with an equality constraint (~) does not translate.
-}

-- | The problem of a hole, or 'Nothing' when the goal does not translate. See Note [A hole as a problem].
holeProblem :: Context -> Maybe Problem
holeProblem context = do
    goal <- given <$> typeOf named (contextGoal context)
    let enclosing = fst <$> contextClause context
        -- A definition of the module among the local variables is a
        -- component from GHC's candidates when its type is a dependent
        -- function type. See Note [Dependent function types].
        locals =
            [ (name, given typ')
            | (name, typ) <- contextLocals context
            , Just name /= enclosing
            , Just typ' <- [typeOf named typ]
            , not (name `elem` contextTopLevel context && isDependentFunction typ')
            ]
        hypotheses = [(name, typ) | (name, typ@(Dependent.TCon ":~:" _)) <- locals]
        scope = Map.fromList [(name, typ) | (name, typ) <- locals, not (isEquality typ)]
        translated =
            [ component
            | (name, typ) <- contextGlobals context
            , Just name /= enclosing
            , name `notElem` map fst locals
            , Just component <- [componentOf name typ]
            , not (combinator component)
            ]
                <> hypothesisComponents
        -- A local variable of a dependent function type, as eq :: foreach
        -- (x :: Fin m) -> r1 x :~: r2 x, is a component with the hole's
        -- names and givens.
        hypothesisComponents =
            [ component
                { componentParameters = map refineParameter (componentParameters component)
                , componentResult = given (componentResult component)
                }
            | (name, typ) <- contextLocals context
            , Just name /= enclosing
            , name `notElem` contextTopLevel context
            , -- See Note [Dependent function types].
            name `notElem` [local | (local, typ') <- locals, not (isDependentFunction typ')]
            , Just component <- [componentWith named name typ]
            ]
        refineParameter parameter = case parameter of
            Foreach name typ -> Foreach name (given typ)
            Argument typ -> Argument (given typ)
        -- The type constructors in the goal, of the local variables' types
        -- with index arguments, the data types with no constructors, and in
        -- the parameters of the components with one of these results, until
        -- nothing changes.
        relevantNames =
            fixpoint
                ( Set.fromList
                    ( typeNames goal
                        <> [name | (_, Dependent.TCon name arguments) <- locals, any isIndex arguments]
                        <> [ nameOf constructor
                           | (_, typ) <- contextGlobals context
                           , constructor <- nonDetEltsUniqSet (tyConsOfType typ)
                           , isDatatype constructor
                           , null (tyConDataCons constructor)
                           ]
                        -- The argument types of the local functions, as the
                        -- Sigma of k :: Sigma a p -> r, but not of the
                        -- module's definitions among the local variables.
                        <> [ name
                           | (local, typ) <- locals
                           , local `notElem` contextTopLevel context
                           , argument <- functionArguments typ
                           , name <- typeNames argument
                           ]
                        -- The result of an ordinary parameter of the
                        -- induction hypothesis that has a dependent function
                        -- type and needs a proof, as the HasTerm of
                        -- renameSubst :: (foreach x -> HasTerm (s x)) -> ...,
                        -- which extsW proves.
                        <> [ name
                           | Just (Induction component _ _) <- [definition]
                           , Argument (Dependent.TCon "foreach" [_, _, body]) <- componentParameters component
                           , Dependent.TCon name _ <- [functionResult body]
                           ]
                    )
                )
        fixpoint names =
            let names' =
                    names
                        <> Set.fromList
                            [ name
                            | component <- translated
                            , Dependent.TCon result _ <- [componentResult component]
                            , result /= ":~:"
                            , result `Set.member` names
                            , parameter <- componentParameters component
                            , name <- typeNames (parameterType parameter)
                            ]
             in if names' == names then names else fixpoint names'
        -- A local variable is always a component: its result can be a type
        -- variable applied to an index, as c x for g :: foreach (x :: a) ->
        -- b x -> c x, which names no type constructor.
        components =
            [ component
            | component <- translated
            , relevant (componentResult component) || componentName component `elem` map componentName hypothesisComponents
            ]
        relevant result = case result of
            Dependent.TCon ":~:" _ -> True
            Dependent.TCon name _ -> name `Set.member` relevantNames
            _ -> False
        definition = do
            (name, patterns) <- contextClause context
            -- The global type has the definition's type variables; the local
            -- one has them as rigid variables.
            typ <- lookup name (contextGlobals context) <|> lookup name (contextLocals context)
            component <- componentOf name typ
            -- The binders of a lambda are arguments after the patterns. A
            -- variable of a retained match has the pattern of its case
            -- alternative (see Note [Retained matches]), and the arguments
            -- get the givens.
            arguments <-
                map (givenIndex . retained) . (<> map IVar (contextLambda context))
                    <$> traverse patternIndex patterns
            guard (length arguments == length (componentParameters component))
            pure
                ( Induction
                    -- The definition's type can be its monomorphic one, so
                    -- the order of the type variables is the signature's.
                    (generalised component){componentTypeArguments = specifiedVariables (fromMaybe typ (contextSignature context))}
                    arguments
                    [ Dependent.Mutual (generalised mutual) sites
                    | (name', typ', sites) <- contextMutual context
                    , Just mutual <- [componentOf name' typ']
                    , all ((== length arguments) . length) sites
                    ]
                )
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
    isDependentFunction typ = case typ of
        Dependent.TCon "foreach" _ -> True
        Dependent.TCon "forall" _ -> True
        _ -> False
    named variable = Map.findWithDefault (nameOf variable) (getKey (getUnique variable)) (contextNames context)
    given = substituteGivens named (map fst (contextLocals context)) (contextGivens context)
    givenIndex index = case given (Dependent.TIndex index) of
        Dependent.TIndex index' -> index'
        _ -> index
    -- A clause's argument that is a variable of a retained match has the
    -- pattern of the alternative. See Note [Retained matches].
    retained index = case index of
        IVar variable | Just pattern <- Map.lookup variable (contextMatches context) -> pattern
        _ -> index
    isIndex argument = case argument of
        Dependent.TIndex _ -> True
        _ -> False
    typeNames typ = case typ of
        Dependent.TCon name arguments -> name : concatMap typeNames arguments
        _ -> []
    parameterType parameter = case parameter of
        Foreach _ typ -> typ
        Argument typ -> typ
    -- The type variables that a type application gives, in order. See
    -- Note [Type arguments of a use] in Data.CFTA.Gen.Synthesis.Dependent.
    specifiedVariables typ = case typ of
        ForAllTy _ (Bndr variable flag) body
            | isSpecifiedForAllTyFlag flag -> nameOf variable : specifiedVariables body
            | otherwise -> specifiedVariables body
        _ -> []
    functionResult typ = case typ of
        Dependent.TCon "->" [_, result] -> functionResult result
        Dependent.TCon "foreach" [_, _, result] -> functionResult result
        _ -> typ
    functionArguments typ = case typ of
        Dependent.TCon "->" [argument, result] -> argument : functionArguments result
        Dependent.TCon "forall" [_, body] -> functionArguments body
        _ -> []
    -- An equality of two variables from equalities only, as Refl, sym, and
    -- trans: the search has these steps itself. A lemma from evidence, as
    -- bumpDeterm :: BumpFin c x y1 -> BumpFin c x y2 -> y1 :~: y2, is not
    -- one, and neither is a lemma with dependent parameters, as canIrr ::
    -- foreach (c1 c2 :: Can b) -> c1 :~: c2.
    combinator component = case componentResult component of
        Dependent.TCon ":~:" [Dependent.TIndex (IVar _), Dependent.TIndex (IVar _)] ->
            and [isEquality typ | Argument typ <- componentParameters component]
                && null [name | Foreach name _ <- componentParameters component]
        _ -> False

{- Note [Givens of a hole]
~~~~~~~~~~~~~~~~~~~~~~~~~~
A match on evidence, as on SleS p in leAntisym (SleS p) (SleS q) = _,
leaves the hole's type in the terms of the definition's signature
(m :~: n), and gives the equalities of the match as givens of the hole's
implications (m ~ 'Succ m1). GHC uses the givens when it checks a candidate,
and the search must use them too. So the plugin substitutes each given
whose one side is an index variable in the goal and in the types of the
local variables, until nothing changes. The plugin unifies the givens (a
constructor is injective, and a call is opaque), so that two matches give
their fields one name: with m ~ 'Succ a and m ~ 'Succ b, a and b are one
variable. Between two variables, the variable that is not local gets the
local one. A call has one value: with lookupEnv e x ~ 'MkClos m d and
lookupEnv e x1 ~ 'MkClos m1 d1, where x and x1 are one variable, m and m1
are one variable, and d and d1 too (evalDeterm in PLFH's
BigStepFunctional). A given from the context of a constructor, as
(lookupEnv e x ~ 'MkClos m d) => ... of Var, is a constraint of the class
(~), and the plugin reads it as an equality too.
-}

{- | A type with the givens of a hole substituted. See Note [Givens of a
hole]. The names are of the local variables.
-}
substituteGivens :: (Var -> Text) -> [Text] -> [Type] -> Dependent.Type -> Dependent.Type
substituteGivens named locals givens = Dependent.substituteType (Dependent.Substitution (Map.map (apply solved) solved) Map.empty)
  where
    equations =
        [ (left', right')
        | predicate <- givens
        , (left, right) <- nominal predicate
        , Just left' <- [indexOf named left]
        , Just right' <- [indexOf named right]
        ]
    -- A primitive equality, or the class (~) or (~~) of a constructor's
    -- context, as lookupEnv e x ~ 'MkClos m d of Var. Coercible is not one.
    nominal predicate = case classifyPredType predicate of
        EqPred NomEq left right -> [(left, right)]
        ClassPred equality arguments
            | getOccString equality `elem` ["~", "~~"]
            , right : left : _ <- reverse arguments ->
                [(left, right)]
        _ -> []
    -- First-order unification of the givens, with injective constructors
    -- and opaque calls.
    solved = close (foldl unify Map.empty equations)
    -- One call has one value: unify the other sides of two givens whose
    -- calls are equal under the unifier, until nothing changes.
    close substitution =
        let valued =
                [ (apply substitution call, other)
                | (left, right) <- equations
                , (call@(ICall _ _), other) <- [(left, right), (right, left)]
                ]
            substitution' = foldl unify substitution [(other, other') | (call, other) <- valued, (call', other') <- valued, call == call']
         in if substitution' == substitution then substitution else close substitution'
    unify substitution (left, right) = case (resolve substitution left, resolve substitution right) of
        (left', right') | left' == right' -> substitution
        (IVar a, IVar b)
            | a `elem` locals -> bind b (IVar a)
            | otherwise -> bind a (IVar b)
        (IVar a, right') -> bind a right'
        (left', IVar b) -> bind b left'
        (ICon c arguments, ICon c' arguments')
            | c == c' && length arguments == length arguments' -> foldl unify substitution (zip arguments arguments')
        _ -> substitution
      where
        bind name index
            | name `occursIn` apply substitution index = substitution
            | otherwise = Map.insert name index substitution
    resolve substitution index = case index of
        IVar name | Just index' <- Map.lookup name substitution -> resolve substitution index'
        _ -> index
    apply substitution index = case index of
        IVar name -> maybe index (apply substitution) (Map.lookup name substitution)
        ICon c arguments -> ICon c (map (apply substitution) arguments)
        ICall f arguments -> ICall f (map (apply substitution) arguments)
    occursIn name index = case index of
        IVar name' -> name == name'
        ICon _ arguments -> any (occursIn name) arguments
        ICall _ arguments -> any (occursIn name) arguments

{- | A component with its free variables as type variables. The type of the
definition that holds the hole can be the definition's monomorphic type,
with the type variables of its signature free, and the induction hypothesis
must instantiate them.
-}
generalised :: Component -> Component
generalised component = component{componentTypeVariables = componentTypeVariables component <> free}
  where
    bound = componentTypeVariables component <> [name | Foreach name _ <- componentParameters component]
    free =
        nubOrd
            [ name
            | typ <- componentResult component : map parameterType (componentParameters component)
            , name <- typeNames typ
            , name `notElem` bound
            , -- The binder of a dependent function type is not free. See
            -- Note [Dependent function types].
            not ("%" `Text.isPrefixOf` name)
            ]
    parameterType parameter = case parameter of
        Foreach _ typ -> typ
        Argument typ -> typ
    typeNames typ = case typ of
        Dependent.TVar name -> [name]
        Dependent.TCon _ arguments -> concatMap typeNames arguments
        Dependent.TIndex index -> indexNames index
    indexNames index = case index of
        IVar name -> [name]
        ICon _ arguments -> concatMap indexNames arguments
        ICall _ arguments -> concatMap indexNames arguments

{- | Whether a type constructor is a data type of values: not a class, a
family, or a promoted constructor. An abstract data type, as a type whose
module does not export its constructors, has no known constructors, so it is
not one either.
-}
isDatatype :: TyCon -> Bool
isDatatype constructor =
    isAlgTyCon constructor
        && not (isClassTyCon constructor)
        && not (isAbstractTyCon constructor)
        && null (isPromotedDataCon_maybe constructor)

{- | The type constructors that some type constructors reach, with them: the
families through their kinds and their equations, the data types through the
types of their constructors, and the promoted constructors through their
types.
-}
reachable :: [TyCon] -> [TyCon]
reachable = reachableBy getOccString

{- | 'reachable', with the given key for the type constructors that it
takes once. 'reachable' takes one type constructor for each name.
-}
reachableBy :: (Ord k) => (TyCon -> k) -> [TyCon] -> [TyCon]
reachableBy key = go Set.empty
  where
    go _ [] = []
    go seen (constructor : rest)
        | key constructor `Set.member` seen = go seen rest
        | otherwise = constructor : go (Set.insert (key constructor) seen) (next constructor <> rest)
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
            <*> result (cab_rhs branch)
    -- A right side of kind Type, as the Vec a n of the lambda of a some type,
    -- is a type. See Note [Equations of a type] in
    -- Data.CFTA.Gen.Dependent.Index.
    result right =
        (Dependent.IndexResult <$> indexOf nameOf right)
            <|> (guard (typeKind right `eqType` liftedTypeKind) *> (Dependent.TypeResult <$> typeOf nameOf right))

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
componentOf = componentWith nameOf

-- | A component of a type, with the names of its variables from the given function.
componentWith :: (Var -> Text) -> Text -> Type -> Maybe Component
componentWith named name typ = do
    let (binders, body) = forAlls typ
    (parameters, result) <- parametersOf body
    Component
        name
        (map (named . fst) binders)
        -- See Note [Type arguments of a use] in Data.CFTA.Gen.Synthesis.Dependent.
        [named variable | (variable, flag) <- binders, isSpecifiedForAllTyFlag flag]
        parameters
        <$> typeOf named result
  where
    forAlls t = case t of
        ForAllTy _ (Bndr variable flag) body -> let (binders, body') = forAlls body in ((variable, flag) : binders, body')
        _ -> ([], t)
    parametersOf t
        | Just t' <- coreView t = parametersOf t'
    parametersOf t = case t of
        DepFunTy _ binder body -> do
            typ' <- typeOf named (varType binder)
            (parameters, result) <- parametersOf body
            pure (Foreach (named binder) typ' : parameters, result)
        FunTy{ft_af = flag, ft_arg = argument, ft_res = result}
            | isVisibleFunArg flag -> do
                typ' <- typeOf named argument
                (parameters, result') <- parametersOf result
                pure (Argument typ' : parameters, result')
            -- GHC solves a class constraint at the use, as the DecEq a of
            -- decEq :: DecEq a => foreach (x :: a) (y :: a) -> Dec (x :~: y).
            -- An equality constraint (~, ~~, Coercible) has information for
            -- the search, so it does not translate.
            | ClassPred cls _ <- classifyPredType argument
            , not (isEqualityClass cls) ->
                parametersOf result
            | otherwise -> Nothing
        ForAllTy{} -> Nothing
        _ -> Just ([], t)

{- Note [The search on GHC's types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The plugin translates each type once (typeOf, indexOf), and the search keeps
Index terms and its own normalForm. A spike on 27c5c24a1c (cfta b08bf3f50)
measured a search on GHC's Type, at -O0, on nine holes of PLFH and
dependent-base.

Correctness. GHC's types can hold the search:
  * normaliseType and normalForm agree on 1370 states, 1072 parameter types
    under foreach binders, and 708 instances of lemma sides (450 reduce).
    These are states of a model search. normaliseType also reduces the
    $lambda families of some types, and numerals.
  * tcMatchTyX_BM matches through one saturated family (go_fam_fam in
    GHC.Core.Unify). It does not match a head variable (s2 x against ids x),
    a partial family in the pattern (mapL (plus m) xs), a pattern under a
    foreach binder, or two occurrences of a variable whose casts differ.
    tcMatchRetainedTyX_BM does not match these either.
  * A small matcher of our own matches what GHC matches (except 2 pairs at
    an ill-kinded state of a :~~: goal), and also these cases. It checks
    the kind of each binding: this removes 3388 bindings of the wrong kind
    that matchIndex accepts.
  * substTy panics when the substituted variable is in the type of a
    function head, as r :: Fin m -> Nat with m := 'Succ n. The in-scope set
    must hold each free Id with its type substituted. With an empty in-scope
    set, substTy captures a foreach binder.
  * normaliseType panics on a TermVarTy of an imported Id, and on a
    TermAppTy whose head is not a function.
  * A raw AppTy (TermVarTy g) x is not TermAppTy g x: build it with mkAppTy.

Cost. A bench job (ghc-bench-job, which runs alone) measured each call at
-O0, the build of the evaluation:
  * normaliseType takes 18 to 54 times the time of normalForm. A memo
    removes most of this cost, because the inputs repeat: 479 distinct
    inputs in 1.35 million calls.
  * A TypeMap lookup takes 6 to 44 times a lookup in a Set of Index terms.
  * tcMatchTyX_BM and the small matcher take 3.4 to 4.1 times matchIndex. A
    memo cannot remove this cost.
The heavy holes make many of these calls: decLE (Succ m) (Succ n) makes 1.35
million normalForm calls and 98 million matchIndex calls, and substitution
n l t makes 35.5 million and 276 million.

Order. The fold of a TypeMap depends on the order of insertion, not on the
uniques (Note [foldTM determinism] in GHC.Data.TrieMap). The search needs Ord
on its states, and GHC's Type has no deterministic Ord. Thus a search on
GHC's types needs Int ids in the order of discovery.

Decision: the search keeps Index terms. normaliseType is for the translation
only, once for each input type (now for numerals only, Note [Numerals of a
Peano type]).
-}

{- | A GHC type as a type of the search, with the names of its variables
from the given function. See Note [A hole as a problem] and Note [The
search on GHC's types].
-}
typeOf :: (Var -> Text) -> Type -> Maybe Dependent.Type
typeOf named typ
    | Just typ' <- coreView typ = typeOf named typ'
typeOf named typ = case typ of
    TyVarTy variable
        | isType variable -> Just (Dependent.TVar (named variable))
        | otherwise -> Dependent.TIndex <$> indexOf named typ
    TyConApp constructor arguments
        -- See Note [Heterogeneous equality].
        | nameOf constructor == ":~~:" ->
            Dependent.TCon ":~:" <$> traverse argument (filterOutInvisibleTypes constructor arguments)
        | isAlgTyCon constructor && null (isPromotedDataCon_maybe constructor) ->
            Dependent.TCon (nameOf constructor) <$> traverse argument (filterOutInvisibleTypes constructor arguments)
    FunTy{ft_af = flag, ft_arg = argument', ft_res = result}
        | isVisibleFunArg flag -> (\a r -> Dependent.TCon "->" [a, r]) <$> typeOf named argument' <*> typeOf named result
    -- See Note [Dependent function types].
    DepFunTy _ binder body -> do
        argument' <- typeOf named (varType binder)
        body' <- typeOf named body
        let bound = "%" <> Text.pack (show (piDepth body'))
        pure
            ( Dependent.TCon
                "foreach"
                [ Dependent.TIndex (IVar bound)
                , argument'
                , Dependent.substituteType (Dependent.Substitution (Map.singleton (named binder) (IVar bound)) Map.empty) body'
                ]
            )
    -- A polymorphic type inside a type, as the f :: forall x. p x -> q x of
    -- mapAll f (AllCons px pxs) = _. See Note [Dependent function types].
    ForAllTy _ (Bndr variable _) body -> do
        body' <- typeOf named body
        let bound = "%" <> Text.pack (show (piDepth body'))
            renamed =
                Dependent.Substitution
                    (Map.singleton (named variable) (IVar bound))
                    (Map.singleton (named variable) (Dependent.TVar bound))
        pure (Dependent.TCon "forall" [Dependent.TIndex (IVar bound), Dependent.substituteType renamed body'])
    _ -> Dependent.TIndex <$> indexOf named typ
  where
    isType variable = typeKind (TyVarTy variable) `eqType` liftedTypeKind
    piDepth typ' = case typ' of
        Dependent.TCon binding (_ : rest) | binding `elem` ["foreach", "forall"] -> 1 + maximum (0 : map piDepth rest)
        Dependent.TCon _ arguments -> maximum (0 : map piDepth arguments)
        _ -> 0 :: Int
    argument a
        | typeKind a `eqType` liftedTypeKind = typeOf named a
        | otherwise = Dependent.TIndex <$> indexOf named a

{- Note [Dependent function types]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The search has no dependent function type. The plugin writes one, as the
RenEq r1 r2 of congRename :: RenEq r1 r2 -> foreach (t :: UTerm m) ->
renameU r1 t :~: renameU r2 t, which is foreach (x :: Fin m) -> r1 x :~: r2 x,
as a type constructor "foreach" with three arguments: the binder, its type,
and the body. The binder has the name %k, where k is the number of foreach
types inside the body (%0 for the innermost), so that two types that differ
only in the names of their binders are one type. No Haskell variable has
such a name, and no substitution binds one.

So the definition's type translates, and the hole has the induction
hypothesis. A local variable of such a type is a variable of the scope, so
that a recursive call can pass it on (congRename eq l), and a component, so
that the search can apply it (eq x). A state of such a type gets a lambda
(Note [Lambdas] in Data.CFTA.Gen.Synthesis.Dependent), as
\x -> congExt eq x.

A polymorphic type inside a type, as the f :: forall x. p x -> q x of
mapAll :: (forall x. p x -> q x) -> All p xs -> All q xs, is the same: a type
constructor "forall" with the binder and the body, and the binder has the
name %k. So the recursive call of mapAll f (AllCons px pxs) = _ passes f on,
and the search applies f to px.
-}

{- Note [Heterogeneous equality]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
dependent-base states a law of vectors whose sides have different lengths
with the heterogeneous equality, as

    appendVecNilR :: foreach (xs :: Vec a n) -> appendVec xs VNil :~~: xs
    appendVecNilR (VCons _x xs) = case appendVecNilR @a xs of HRefl -> HRefl

The plugin translates a :~~: b as the equality a :~: b, so the search uses
the induction hypothesis and the lemmas of this type. When the goal is a
heterogeneous equality, the plugin writes each Refl of a candidate as HRefl.
A candidate that matches on a lemma of the other equality is wrong, and GHC
rejects it.
-}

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
        -- A section of the equality, as the (:~:) x of In x xs = Any ((:~:) x)
        -- xs. See Note [Sections of the equality] in Data.CFTA.Gen.Dependent.Index.
        | nameOf constructor == ":~:" ->
            ICon ":~:" <$> traverse (indexOf named) (filterOutInvisibleTypes constructor arguments)
    -- A call of a variable: f x is TermAppTy f x for a term variable f, and a
    -- further argument or a type variable's argument is an AppTy.
    TermAppTy function argument -> (\argument' -> ICall (named function) [argument']) <$> indexOf named argument
    AppTy function argument -> do
        function' <- indexOf named function
        argument' <- indexOf named argument
        case function' of
            IVar name -> Just (ICall name [argument'])
            ICall name arguments -> Just (ICall name (arguments <> [argument']))
            ICon _ _ -> Nothing
    -- A cast changes only the kind: with n ~ 'Succ n1, GHC writes the field
    -- y :: Fin ('Succ n2) of a match as y |> co to give it the kind
    -- Fin ('Succ n1).
    CastTy inner _ -> indexOf named inner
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

{- Note [Retained matches]
~~~~~~~~~~~~~~~~~~~~~~~~~~
The fork can write the clauses of a definition with foreach arguments as one
clause with a case on each such argument (tryDesugarNestedRetainedMatches in
GHC.Tc.Gen.Match, entry 10 of pita-notes.md):

    congRename eq (UApp l r) = _    is    congRename eq t = case t of UApp l r -> _

The hole's context then has the clause congRename eq t, the case
expression, and its alternative UApp l r. The induction hypothesis needs
the arguments of the source clause: congRename eq l is a recursive call on
a smaller argument only for the argument UApp l r. So the plugin pairs each
case alternative with one pattern between the hole and its clause with the
case expression around it, and when the scrutinee is a variable, the
variable has the alternative's pattern in the clause's arguments.

Only an argument that is the variable itself takes the pattern. On Wave 18
(d97fedfd48), the clause of splitAtAppendVec (Succ n) (VCons x xs) = _ keeps
its source patterns, and a case alternative binds xs to VCons x xs too. A
substitution inside the patterns made the argument VCons x (VCons x xs), and
the recursive call on VCons x xs, which loops, was smaller than it.
-}

{- | The values of the variables of the case expressions around a hole: each
scrutinee that is a variable, with the pattern of the alternative that holds
the hole, from the innermost context out. See Note [Retained matches].
-}
caseRefinements :: [HsCtxt] -> [(Text, Index)]
caseRefinements contexts = case contexts of
    MatchInCtxt match : rest
        | CaseAlt <- m_ctxt match
        , [pattern] <- unLoc (m_pats match)
        , ExprCtxt (HsCase _ scrutinee _) : rest' <- dropWhile (not . isExpression) rest
        , Just variable <- variableOf (unLoc scrutinee)
        , Just value <- patternIndex pattern ->
            (variable, value) : caseRefinements rest'
        | FunRhs{} <- m_ctxt match -> []
    _ : rest -> caseRefinements rest
    [] -> []
  where
    isExpression context = case context of
        ExprCtxt _ -> True
        _ -> False
    variableOf expression = case expression of
        HsVar _ occurrence -> Just (nameOf (unLocWithUserRdr occurrence))
        HsPar _ inner -> variableOf (unLoc inner)
        _ -> Nothing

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

{- | A pattern of a clause as an index term: a variable, a constructor of
patterns, or the variable _ for a wildcard. The hole's type names the binder
of a wildcard on a foreach argument _, and no candidate can use it.
-}
patternIndex :: LPat GhcRn -> Maybe Index
patternIndex pattern = case unLoc pattern of
    VarPat _ variable -> Just (IVar (nameOf (unLoc variable)))
    WildPat _ -> Just (IVar "_")
    ParPat _ inner -> patternIndex inner
    BangPat _ inner -> patternIndex inner
    -- The alias names the argument, as the m of foldrMonoidSeed f z
    -- m@(MkMonoidLaws assoc _ _) (x : xs) w = _: the induction hypothesis
    -- passes m on.
    AsPat _ alias _ -> Just (IVar (nameOf (unLoc alias)))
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
    AsPat _ alias inner -> unLoc alias : patternVariables inner
    ConPat{pat_args = arguments} -> case arguments of
        PrefixCon _ fields -> concatMap patternVariables fields
        InfixCon _ left right -> patternVariables left <> patternVariables right
        _ -> []
    _ -> []
