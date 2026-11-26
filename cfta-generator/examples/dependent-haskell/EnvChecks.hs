{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
-- | The proof by induction on evidence that cfta-proof-search finds.
module EnvChecks where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import EnvDefs (Env (..), Fin (..), lookupEnv)
import Data.Nat.Dependent (Nat (..))

type EnvLookup :: forall n. Env n -> Fin n -> Nat -> Type
data EnvLookup e x c where
    ELZ :: EnvLookup ('ECons c e) 'FZ c
    ELS :: EnvLookup e x c -> EnvLookup ('ECons other e) ('FS x) c

lookupEvidence :: EnvLookup e x c -> lookupEnv e x :~: c
lookupEvidence pr = case pr of { ELZ -> Refl; ELS pr' -> lookupEvidence pr' }
