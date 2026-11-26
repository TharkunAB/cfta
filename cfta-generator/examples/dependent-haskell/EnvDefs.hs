{-# LANGUAGE DataKinds, ExperimentalDependentTypes, GADTs, TypeFamilies, TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}
-- | Environments indexed by their length, as in PLFH's BigStep chapter, with
-- naturals in place of closures.
module EnvDefs (Fin (..), Env (..), lookupEnv) where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..))

data Fin :: Nat -> Type where
    FZ :: Fin ('Succ n)
    FS :: Fin n -> Fin ('Succ n)

data Env :: Nat -> Type where
    ENil :: Env 'Zero
    ECons :: Nat -> Env n -> Env ('Succ n)

lookupEnv :: Env n -> Fin n -> Nat
lookupEnv (ECons c _) FZ = c
lookupEnv (ECons _ e) (FS x) = lookupEnv e x
