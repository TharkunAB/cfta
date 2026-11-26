{-# LANGUAGE AllowAmbiguousTypes, GADTs, Modifiers, PolyKinds, RankNTypes, TypeOperators #-}
-- | A cong that takes its function as a type argument, as the cong of HaskLib
-- did. PiTANoRefl uses it, so that the check covers the term form of a proof
-- with a type application (Note [Writing a proof as a term] in
-- Data.CFTA.Gen.Synthesis.Dependent).
module TypeCong (cong) where

import Data.Type.Equality ((:~:) (..))
import GHC.Matchability (Matchability)

cong :: forall {a} {b} {m :: Matchability} (f :: a %m -> b) x y. x :~: y -> f x :~: f y
cong Refl = Refl
