{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
-- | The whole proofs that cfta-proof-search finds for the Induction chapter of
-- PLFH by a case split. A lemma that a candidate only uses has no proof here.
module PlfhSplits where

import Data.Nat.Dependent (Nat (..), plus)
import Data.Type.Equality.Dependent ((:~:) (..))
import PlfhDefs (times)

plusAssoc :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> plus (plus m n) p :~: plus m (plus n p)
plusAssoc = undefined

plusSwap :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> plus m (plus n p) :~: plus n (plus m p)
plusSwap = undefined

timesZeroR :: foreach (m :: Nat) -> times m 'Zero :~: 'Zero
timesZeroR m = case m of { Zero -> Refl; Succ m' -> timesZeroR m' }

timesDistribPlus :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> times (plus m n) p :~: plus (times m p) (times n p)
timesDistribPlus m n p = case m of { Zero -> Refl; Succ m' -> (case timesDistribPlus m' n p of Refl -> case plusAssoc p (times m' p) (times n p) of Refl -> Refl) }

timesAssoc :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> times (times m n) p :~: times m (times n p)
timesAssoc m n p = case m of { Zero -> Refl; Succ m' -> (case timesDistribPlus n (times m' n) p of Refl -> case timesAssoc m' n p of Refl -> Refl) }

timesSuccR :: foreach (m :: Nat) -> foreach (n :: Nat) -> times m ('Succ n) :~: plus m (times m n)
timesSuccR m n = case m of { Zero -> Refl; Succ m' -> (case timesSuccR m' n of Refl -> case plusSwap n m' (times m' n) of Refl -> Refl) }
