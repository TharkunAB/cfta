{-# LANGUAGE DataKinds, DependentTypes, NoImplicitPrelude, TypeFamilies, TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}
-- | The list functions of the Lists chapter of PLFH.
module ListDefs (map (..), rev (..), shunt (..), foldr (..)) where

import Prelude.Dependent hiding (map)
import GHC.Types (List)

map :: (a -> b) -> List a -> List b
map _ [] = []
map f (x : xs) = f x : map f xs

rev :: List a -> List a
rev [] = []
rev (x : xs) = rev xs ++ [x]

shunt :: List a -> List a -> List a
shunt [] ys = ys
shunt (x : xs) ys = shunt xs (x : ys)

foldr :: (a -> b -> b) -> b -> List a -> b
foldr _ z [] = z
foldr f z (x : xs) = f x (foldr f z xs)
