{-# LANGUAGE AllowAmbiguousTypes, DataKinds, ExperimentalDependentTypes, GADTs, TypeOperators #-}
-- | The first candidates that cfta-proof-search finds for goals of relations
-- and vectors, as the bodies of their definitions.
module EvidenceSplits where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus)

data LE :: Nat -> Nat -> Type where
    ZleN :: LE 'Zero n
    SleS :: LE m n -> LE ('Succ m) ('Succ n)

data Vec a (n :: Nat) where
    VNil :: Vec a 'Zero
    VCons :: a -> Vec a n -> Vec a ('Succ n)

oneLeTwo :: LE ('Succ 'Zero) ('Succ ('Succ 'Zero))
oneLeTwo = SleS ZleN

leRefl :: foreach (n :: Nat) -> LE n n
leRefl n = case n of { Zero -> ZleN; Succ n' -> SleS (leRefl n') }

plusMonoR :: foreach (n :: Nat) -> LE p q -> LE (plus n p) (plus n q)
plusMonoR n pq = case n of { Zero -> pq; Succ n' -> SleS (plusMonoR n' pq) }

leTrans :: LE m n -> LE n p -> LE m p
leTrans pmn pnp = case pmn of { ZleN -> ZleN; SleS pmn' -> (case pnp of { SleS pnp' -> SleS (leTrans pmn' pnp') }) }

twoOf :: a -> Vec a ('Succ ('Succ 'Zero))
twoOf x = VCons x (VCons x VNil)

vappend :: Vec a m -> Vec a n -> Vec a (plus m n)
vappend xs ys = case xs of { VNil -> ys; VCons x xs' -> VCons x (vappend xs' ys) }

appendBoth :: Vec a m -> Vec a n -> Vec a (plus m n)
appendBoth xs ys = vappend xs ys

consFront :: a -> Vec a n -> Vec a ('Succ n)
consFront x ys = VCons x ys

replicateV :: foreach (n :: Nat) -> a -> Vec a n
replicateV n x = case n of { Zero -> VNil; Succ n' -> VCons x (replicateV n' x) }
