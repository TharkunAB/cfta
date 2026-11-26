{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
module SplitPlusAssoc where
import Data.Nat.Dependent (Nat (..), plus)
import Data.Type.Equality.Dependent ((:~:) (..))
plusAssoc :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> plus (plus m n) p :~: plus m (plus n p)
plusAssoc m n p = case m of { Zero -> Refl; Succ m' -> (case plusAssoc m' n p of Refl -> Refl) }
