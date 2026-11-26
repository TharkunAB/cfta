{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
module SplitPlusZero where
import Data.Nat.Dependent (Nat (..), plus)
import Data.Type.Equality.Dependent ((:~:) (..))
plusZero :: foreach (m :: Nat) -> plus m 'Zero :~: m
plusZero m = case m of { Zero -> Refl; Succ m' -> (case plusZero m' of Refl -> Refl) }
