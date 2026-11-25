{-# LANGUAGE CPP #-}

{- | The parts of the GHC API that differ between GHC 9.14 and the GHC 10.1 of
the Dependent Haskell fork. The other modules of the package import these
names from here and have no CPP. See Note [Two versions of GHC].
-}
module Data.CFTA.GHC.Internal.Compat (
    -- * Wired-in types and constructors
    intTy,
    liftedTypeKind,
    listTyCon,
    unitTyCon,
    tupleDataCon,
    consDataCon,
    nilDataCon,
    mkListTy,
    alphaTy,
    betaTy,

    -- * Keys of classes
    dataToTagClassKey,
    eqClassKey,
    foldableClassKey,
    hasFieldClassKey,
    ipClassKey,
    knownCharClassKey,
    knownNatClassKey,
    knownSymbolClassKey,
    ordClassKey,
    showClassKey,
    traversableClassKey,
    typeableClassKey,
    unsatisfiableClassKey,
    withDictClassKey,

    -- * Modules
    gHC_INTERNAL_BASE,
    gHC_INTERNAL_ERR,
    gHC_INTERNAL_UNSAFE_COERCE,

    -- * Contexts of the typechecker
    ReportRedundantConstraints (NoRRC),
    UserTypeCtxt (ExprSigCtxt),

    -- * Types
    Bound,
    boundVariable,
    splitSigma,
    splitFunctionType,
    functionType,
    forAllBinder,
    constructorType,
    metaInfoKey,
    literalText,

    -- * The typechecker
    skolemise,
    runInteractive,

    -- * The driver
    interpreter,
) where

import Data.Word (Word64)

import GHC.Core.DataCon (DataCon)
import GHC.Core.Multiplicity (Scaled)
import GHC.Core.TyCo.Rep (TyLit (..), Type (..))
import GHC.Data.FastString (unpackFS)
import GHC.Driver.Backend (Backend)
import GHC.Driver.Env (HscEnv)
import GHC.Tc.Module (runTcInteractive)
import GHC.Tc.Types (TcRn)
import GHC.Tc.Types.Origin (SkolemInfo)
import GHC.Tc.Utils.Instantiate (topSkolemise)
import GHC.Tc.Utils.Monad (TcM)
import GHC.Tc.Utils.TcType (
    MetaInfo (..),
    TcRhoType,
    TcSigmaType,
    TcTyVar,
    ThetaType,
    tcSplitFunTys,
    tcSplitNestedSigmaTys,
 )
import GHC.Types.Var (EvVar, TyVar, VarBndr (Bndr), binderVar)

#if MIN_VERSION_ghc(10,1,0)
import GHC.Builtin.KnownKeys (
    dataToTagClassKey,
    eqClassKey,
    foldableClassKey,
    hasFieldClassKey,
    ipClassKey,
    knownCharClassKey,
    knownNatClassKey,
    knownSymbolClassKey,
    ordClassKey,
    showClassKey,
    traversableClassKey,
    typeableClassKey,
    unsatisfiableClassKey,
    withDictClassKey,
 )
import GHC.Builtin.Modules (gHC_INTERNAL_BASE, gHC_INTERNAL_ERR, gHC_INTERNAL_UNSAFE_COERCE)
import GHC.Builtin.WiredIn.Prim (alphaTy, betaTy)
import GHC.Builtin.WiredIn.Types (consDataCon, intTy, liftedTypeKind, listTyCon, manyDataConTy, mkListTy, nilDataCon, tupleDataCon, unitTyCon)
import GHC.Core.DataCon (dataConWrapperType)
import GHC.Core.TyCo.Rep (Matchability)
import GHC.Core.Type (mkVisFunTysManyU)
import GHC.Driver.Backend (bytecodeBackend)
import GHC.Tc.Types.ErrCtxt (ReportRedundantConstraints (NoRRC), UserTypeCtxt (ExprSigCtxt))
import GHC.Tc.Utils.Monad (TcMPluginHandling (StartAndStopTcMPlugins))
import GHC.Types.Var (isVisibleFunArg)
import GHC.Utils.Outputable (showPprUnsafe)
#else
import GHC.Builtin.Names (
    dataToTagClassKey,
    eqClassKey,
    foldableClassKey,
    gHC_INTERNAL_BASE,
    gHC_INTERNAL_ERR,
    gHC_INTERNAL_UNSAFE_COERCE,
    hasFieldClassNameKey,
    ipClassKey,
    knownCharClassNameKey,
    knownNatClassNameKey,
    knownSymbolClassNameKey,
    ordClassKey,
    showClassKey,
    traversableClassKey,
    typeableClassKey,
    unsatisfiableClassNameKey,
    withDictClassKey,
 )
import GHC.Builtin.Types (consDataCon, intTy, liftedTypeKind, listTyCon, mkListTy, nilDataCon, tupleDataCon, unitTyCon)
import GHC.Builtin.Types.Prim (alphaTy, betaTy)
import GHC.Core.DataCon (dataConNonlinearType)
import GHC.Core.Type (mkVisFunTysMany)
import GHC.Driver.Backend (interpreterBackend)
import GHC.Tc.Types.Origin (ReportRedundantConstraints (NoRRC), UserTypeCtxt (ExprSigCtxt))
import GHC.Types.Unique (Unique)
#endif

{- Note [Two versions of GHC]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The package builds with GHC 9.14 and with the GHC 10.1 of the Dependent
Haskell fork (branch dependent-haskell of the cfta repository). GHC 10.1
moves the wired-in names (GHC.Builtin.Types becomes
GHC.Builtin.WiredIn.Types, and GHC.Builtin.Names becomes
GHC.Builtin.KnownKeys and GHC.Builtin.Modules), and it renames some keys of
classes (hasFieldClassNameKey becomes hasFieldClassKey). The fork also gives
each forall and each arrow a matchability, so that a forall binder from
tcSplitNestedSigmaTys and instanceSig is a pair of a matchability and a type
variable ('Bound'), and tcSplitFunTys also gives the matchabilities. The
fork's Type has more constructors (TermVarTy, TermAppTy, DepFunTy, and
others), so that a traversal of a type must have a case for the other
constructors.

This module holds every difference, behind MIN_VERSION_ghc. CPP only
selects whole declarations and imports, so that fourmolu formats the module.
-}

#if MIN_VERSION_ghc(10,1,0)
-- | A bound type variable of a forall: the fork gives it a matchability.
type Bound = (Matchability, TyVar)

-- | The type variable of a bound type variable.
boundVariable :: Bound -> TyVar
boundVariable = snd
#else
-- | A bound type variable of a forall.
type Bound = TyVar

-- | The type variable of a bound type variable.
boundVariable :: Bound -> TyVar
boundVariable = id

hasFieldClassKey, knownCharClassKey, knownNatClassKey, knownSymbolClassKey, unsatisfiableClassKey :: Unique
hasFieldClassKey = hasFieldClassNameKey
knownCharClassKey = knownCharClassNameKey
knownNatClassKey = knownNatClassNameKey
knownSymbolClassKey = knownSymbolClassNameKey
unsatisfiableClassKey = unsatisfiableClassNameKey
#endif

{- | The bound type variables, the context, and the body of a type, as
'tcSplitNestedSigmaTys' gives them, without the matchabilities.
-}
splitSigma :: Type -> ([TyVar], ThetaType, Type)
splitSigma typ = case tcSplitNestedSigmaTys typ of
    (bound, theta, body) -> (map boundVariable bound, theta, body)

-- | The arguments and the result of a function type, as 'tcSplitFunTys' gives them.
splitFunctionType :: Type -> ([Scaled Type], Type)
#if MIN_VERSION_ghc(10,1,0)
splitFunctionType typ = case tcSplitFunTys typ of
    (_, arguments, result) -> (arguments, result)
#else
splitFunctionType = tcSplitFunTys
#endif

-- | The type of a function from the arguments to the result, with unrestricted runtime arrows.
functionType :: [Type] -> Type -> Type
#if MIN_VERSION_ghc(10,1,0)
functionType = mkVisFunTysManyU
#else
functionType = mkVisFunTysMany
#endif

-- | The bound variable and the body of a forall type.
forAllBinder :: Type -> Maybe (TyVar, Type)
#if MIN_VERSION_ghc(10,1,0)
forAllBinder typ = case typ of
    ForAllTy _ (Bndr variable _) body -> Just (variable, body)
    _ -> Nothing
#else
forAllBinder typ = case typ of
    ForAllTy (Bndr variable _) body -> Just (variable, body)
    _ -> Nothing
#endif

{- | The type of a data constructor with unrestricted arrows, as GHC's own
hole fits check it: a field is linear in the constructor's own type.
-}
constructorType :: DataCon -> Type
#if MIN_VERSION_ghc(10,1,0)
constructorType = unrestricted . dataConWrapperType
  where
    unrestricted typ = case typ of
        ForAllTy matchability binder body -> ForAllTy matchability binder (unrestricted body)
        FunTy{ft_af = flag, ft_res = result}
            | isVisibleFunArg flag -> typ{ft_mult = manyDataConTy, ft_res = unrestricted result}
            | otherwise -> typ{ft_res = unrestricted result}
        _ -> typ
#else
constructorType = dataConNonlinearType
#endif

-- | A number for each kind of unification variable.
metaInfoKey :: MetaInfo -> Word64
#if MIN_VERSION_ghc(10,1,0)
metaInfoKey info = case info of
    TauTv -> 0
    TyVarTv -> 1
    RuntimeUnkTv -> 2
    GivenCycleBreakerTv -> 3
    ConcreteTv _ -> 4
#else
metaInfoKey info = case info of
    TauTv -> 0
    TyVarTv -> 1
    RuntimeUnkTv -> 2
    CycleBreakerTv -> 3
    ConcreteTv _ -> 4
#endif

-- | A type literal as text: a letter for its kind, then its value.
literalText :: TyLit -> String
#if MIN_VERSION_ghc(10,1,0)
literalText literal = case literal of
    NumTyLit number -> 'n' : show number
    StrTyLit string -> 's' : unpackFS string
    CharTyLit character -> ['c', character]
    other -> 'o' : showPprUnsafe other
#else
literalText literal = case literal of
    NumTyLit number -> 'n' : show number
    StrTyLit string -> 's' : unpackFS string
    CharTyLit character -> ['c', character]
#endif

{- | 'topSkolemise': the skolems, the givens, and the rho type. The fork also
gives implications, which a hole of a signature does not need.
-}
skolemise :: SkolemInfo -> TcSigmaType -> TcM ([TcTyVar], [EvVar], TcRhoType)
#if MIN_VERSION_ghc(10,1,0)
skolemise information signature = do
    (_, skolems, givens, rho, _) <- topSkolemise information signature
    pure (map (binderVar . snd . snd) skolems, givens, rho)
#else
skolemise information signature = do
    (_, skolems, givens, rho) <- topSkolemise information signature
    pure (map (binderVar . snd) skolems, givens, rho)
#endif

-- | Run a typechecker action in the interactive context, as GHCi does for @:type@.
runInteractive :: HscEnv -> TcRn a -> IO (Maybe a)
#if MIN_VERSION_ghc(10,1,0)
runInteractive environment action = snd <$> runTcInteractive StartAndStopTcMPlugins environment action
#else
runInteractive environment action = snd <$> runTcInteractive environment action
#endif

-- | The backend of GHCi: byte code for the interpreter.
interpreter :: Backend
#if MIN_VERSION_ghc(10,1,0)
interpreter = bytecodeBackend
#else
interpreter = interpreterBackend
#endif
