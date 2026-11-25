{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
module SplitPlusCommN where
import HaskLib hiding (plusComm)
plusComm :: foreach (m :: Nat) -> foreach (n :: Nat) -> plus m n :~: plus n m
plusComm m n = case n of { Zero -> plusZero m; Succ n' -> (case plusSucc m n' of Refl -> case plusComm m n' of Refl -> Refl) }
