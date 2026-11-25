{-# LANGUAGE DataKinds, ExperimentalDependentTypes, TypeFamilies, TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}
-- | The list functions of the Lists chapter of PLFH.
module ListDefs (map, rev, shunt, foldr) where

import Prelude hiding (foldr, map)

map :: (a -> b) -> [a] -> [b]
map _ [] = []
map f (x : xs) = f x : map f xs

rev :: [a] -> [a]
rev [] = []
rev (x : xs) = rev xs ++ [x]

shunt :: [a] -> [a] -> [a]
shunt [] ys = ys
shunt (x : xs) ys = shunt xs (x : ys)

foldr :: (a -> b -> b) -> b -> [a] -> b
foldr _ z [] = z
foldr f z (x : xs) = f x (foldr f z xs)
