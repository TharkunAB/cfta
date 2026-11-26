{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
module SplitPlusCommM where
import Data.Nat.Dependent (Nat (..), plus)
import Data.Nat.Dependent.Properties (plusSucc, plusZero)
import Data.Type.Equality.Dependent ((:~:) (..))
plusComm :: foreach (m :: Nat) -> foreach (n :: Nat) -> plus m n :~: plus n m
plusComm m n = case m of { Zero -> (case plusZero n of Refl -> Refl); Succ m' -> (case plusComm m' n of Refl -> case plusSucc n m' of Refl -> Refl) }
