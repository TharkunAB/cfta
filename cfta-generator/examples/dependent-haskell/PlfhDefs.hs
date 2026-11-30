{-# LANGUAGE DataKinds, DependentTypes, TypeFamilies, TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}
-- | The arithmetic of the Naturals chapter of PLFH, over dependent-base's naturals.
module PlfhDefs (times (..), pow (..), monus (..)) where

import Data.Nat.Dependent (Nat (..), plus)

times :: Nat -> Nat -> Nat
times Zero _ = Zero
times (Succ m) n = plus n (times m n)

pow :: Nat -> Nat -> Nat
pow _ Zero = Succ Zero
pow m (Succ n) = times m (pow m n)

monus :: Nat -> Nat -> Nat
monus m Zero = m
monus Zero (Succ _) = Zero
monus (Succ m) (Succ n) = monus m n
