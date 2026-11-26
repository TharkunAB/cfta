{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
-- | The step cases that cfta-proof-search finds for the Induction chapter of
-- PLFH. A lemma that a candidate only uses has no proof here.
module PlfhInduction where

import Data.Nat.Dependent (Nat (..), plus)
import Data.Type.Equality.Dependent ((:~:) (..))
import PlfhDefs (pow, times)

plusAssoc :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> plus (plus m n) p :~: plus m (plus n p)
plusAssoc = undefined

plusComm :: foreach (m :: Nat) -> foreach (n :: Nat) -> plus m n :~: plus n m
plusComm = undefined

plusSwap :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> plus m (plus n p) :~: plus n (plus m p)
plusSwap m n p = case plusAssoc m n p of Refl -> case plusComm m n of Refl -> case plusAssoc n m p of Refl -> Refl

timesDistribPlus :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> times (plus m n) p :~: plus (times m p) (times n p)
timesDistribPlus Zero _ _ = Refl
timesDistribPlus (Succ m) n p = case timesDistribPlus m n p of Refl -> case plusAssoc p (times m p) (times n p) of Refl -> Refl

timesAssoc :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> times (times m n) p :~: times m (times n p)
timesAssoc Zero _ _ = Refl
timesAssoc (Succ m) n p = case timesDistribPlus n (times m n) p of Refl -> case timesAssoc m n p of Refl -> Refl

timesZeroR :: foreach (m :: Nat) -> times m 'Zero :~: 'Zero
timesZeroR Zero = Refl
timesZeroR (Succ m) = timesZeroR m

timesSuccR :: foreach (m :: Nat) -> foreach (n :: Nat) -> times m ('Succ n) :~: plus m (times m n)
timesSuccR Zero _ = Refl
timesSuccR (Succ m) n = case timesSuccR m n of Refl -> case plusSwap n m (times m n) of Refl -> Refl

timesComm :: foreach (m :: Nat) -> foreach (n :: Nat) -> times m n :~: times n m
timesComm Zero n = case timesZeroR n of Refl -> Refl
timesComm (Succ m) n = case timesComm m n of Refl -> case timesSuccR n m of Refl -> Refl

timesSwap :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> times m (times n p) :~: times n (times m p)
timesSwap m n p = case timesAssoc m n p of Refl -> case timesComm m n of Refl -> case timesAssoc n m p of Refl -> Refl

timesInterchange :: foreach (a :: Nat) -> foreach (b :: Nat) -> foreach (c :: Nat) -> foreach (d :: Nat)
                 -> times (times a b) (times c d) :~: times (times a c) (times b d)
timesInterchange a b c d = case timesAssoc a b (times c d) of Refl -> case timesSwap b c d of Refl -> case timesAssoc a c (times b d) of Refl -> Refl

powPlus :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> pow m (plus n p) :~: times (pow m n) (pow m p)
powPlus _ Zero _ = undefined
powPlus m (Succ k) p = case powPlus m k p of Refl -> case timesAssoc m (pow m k) (pow m p) of Refl -> Refl

powTimes :: foreach (m :: Nat) -> foreach (n :: Nat) -> foreach (p :: Nat) -> pow (pow m n) p :~: pow m (times n p)
powTimes _ _ Zero = undefined
powTimes m n (Succ k) = case powTimes m n k of Refl -> case powPlus m n (times n k) of Refl -> case timesSuccR n k of Refl -> Refl
