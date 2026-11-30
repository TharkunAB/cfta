{-# LANGUAGE DataKinds, DependentTypes, TypeFamilies, TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}
-- | An accumulating reverse, for the accumulator case of the candidates.
module PitaDefs (revOnto (..)) where
import GHC.Types (List)

revOnto :: List a -> List a -> List a
revOnto [] acc = acc
revOnto (x : xs) acc = revOnto xs (x : acc)
