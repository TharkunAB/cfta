{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
module SplitPlusZero where
import HaskLib hiding (plusZero)
plusZero :: foreach (m :: Nat) -> plus m 'Zero :~: m
plusZero m = case m of { Zero -> Refl; Succ m' -> (case plusZero m' of Refl -> Refl) }
