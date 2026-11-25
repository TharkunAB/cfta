{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
module SplitPlusCommM where
import HaskLib hiding (plusComm)
plusComm :: foreach (m :: Nat) -> foreach (n :: Nat) -> plus m n :~: plus n m
plusComm m n = case m of { Zero -> (case plusZero n of Refl -> Refl); Succ m' -> (case plusComm m' n of Refl -> case plusSucc n m' of Refl -> Refl) }
