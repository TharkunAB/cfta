{-# LANGUAGE DataKinds, EmptyCase, DependentTypes, GADTs, LambdaCase, NoListTuplePuns, TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Data.CFTA.GHC.Dependent #-}
-- | Holes for the PiTA plugin. check.sh compares the fits with PiTAHoles.golden.
module PiTAHoles where

import Data.Kind (Type)
import Data.Void (Void)
import GHC.Sigma (Sigma (Pair))
import Data.Type.Equality (sym)
import Data.List.Dependent (append, size, takeSize)
import Data.List.Dependent.All (Any (..), Elem)
import Data.List.Dependent.Properties
    ( appendAssoc
    , lengthAppend
    , lengthAppendList
    , lengthMap
    , lengthMapZip
    , lengthReverse
    , lengthTakeSize
    , lengthZip
    , lengthZipMap
    , lengthZipWith
    )
import Data.Nat.Dependent (Nat (..), Size, eqSize, minSize, natToInt, plus)
import Data.Nat.Dependent.Properties (congFirst, congSucc, eqSizeRefl, plusAssoc, plusSucc)
import Data.Type.Equality.Dependent ((:~:) (..), cong, gcastWith, rewrite, trans, withEquality)
import GHC.Types (List)

-- A lemma of dependent-base proves the goal.
zipLaw :: forall a b. foreach (xs :: List a) -> foreach (ys :: List b) -> size (zip xs ys) :~: minSize (size xs) (size ys)
zipLaw xs ys = _

-- A step case with the induction hypothesis as an argument, as in PLFH.
stepCase :: foreach (m :: Nat) -> foreach (n :: Nat) -> plus m n :~: plus n m -> plus ('Succ m) n :~: plus n ('Succ m)
stepCase m n ih = _

-- A proof by induction. The other definitions of this module with this type
-- prove it, so the search does not split on m.
plusZeroR :: foreach (m :: Nat) -> plus m 'Zero :~: m
plusZeroR m = _

-- A proof by cases: no definition has this type, so the search splits on m.
minSizeZero :: foreach (m :: Nat) -> minSize m 'Zero :~: 'Zero
minSizeZero m = _

-- A clause of a proof by induction: the induction hypothesis plusZeroR' m
-- proves it, and the other definitions with this type prove it too and
-- come first.
plusZeroR' :: foreach (m :: Nat) -> plus m 'Zero :~: m
plusZeroR' Zero = Refl
plusZeroR' (Succ m) = _

data LE :: Nat -> Nat -> Type where
    ZleN :: LE 'Zero n
    SleS :: LE m n -> LE ('Succ m) ('Succ n)

-- A constructor and the induction hypothesis.
leRefl :: foreach (n :: Nat) -> LE n n
leRefl Zero = ZleN
leRefl (Succ n) = _

data Vec a (n :: Nat) where
    VNil :: Vec a 'Zero
    VCons :: a -> Vec a n -> Vec a ('Succ n)

-- A transport along a lemma of this module.
vecPlusZero :: foreach (n :: Nat) -> Vec a n -> Vec a (plus n 'Zero)
vecPlusZero n v = _

-- A lemma that uses the definition of the hole is not a fit, because it
-- loops: plusZeroR m is the fit, and plusZeroL m is not.
plusZeroL :: foreach (m :: Nat) -> plus m 'Zero :~: m
plusZeroL m = plusZeroLoop m

plusZeroLoop :: foreach (m :: Nat) -> plus m 'Zero :~: m
plusZeroLoop m = _

-- A match on evidence gives the hole givens (m ~ 'Succ m1), and the
-- induction hypothesis on the fields proves the goal.
leAntisym :: LE m n -> LE n m -> m :~: n
leAntisym ZleN ZleN = Refl
leAntisym (SleS p) (SleS q) = _

-- A decision: the equality of different constructors has no value, so its
-- negation is an empty case. The step case matches on the recursive call,
-- and its negation matches on Refl.
data Dec p where
    Yes :: p -> Dec p
    No :: (p -> Void) -> Dec p

decEqNat :: foreach (m :: Nat) -> foreach (n :: Nat) -> Dec (m :~: n)
decEqNat Zero Zero = Yes Refl
decEqNat Zero (Succ n) = _
decEqNat (Succ m) Zero = No (\case {})
decEqNat (Succ m) (Succ n) = _

-- A wildcard on a foreach argument: the hole's type names the element _, and
-- the induction hypothesis is appendNilR xs.
appendNilR :: forall a. foreach (xs :: List a) -> (xs ++ []) :~: xs
appendNilR [] = Refl
appendNilR (_ : xs) = _

-- Mutual recursion: minSizeSelf' calls minSizeSelf with its own argument, so
-- a call of it on a field of the clause's argument is smaller, and it is a
-- fit. minSizeUp calls minSizeSelf with a larger argument, so a call of it
-- loops, and it is not a fit.
minSizeSelf :: foreach (m :: Nat) -> minSize m m :~: m
minSizeSelf Zero = Refl
minSizeSelf (Succ m) = _

minSizeSelf' :: foreach (m :: Nat) -> minSize m m :~: m
minSizeSelf' m = minSizeSelf m

minSizeUp :: foreach (m :: Nat) -> minSize m m :~: m
minSizeUp m = case minSizeSelf (Succ m) of Refl -> Refl

-- A unit type: the constructor and the calls of the cycle are the fits.
data Token = Token

-- A call that would loop through a definition that grows the argument of
-- its call of the hole's definition in another clause: tokenGrow p is not a
-- fit of tokenAt (Succ p) = _.
tokenAt :: Nat -> Token
tokenAt Zero = Token
tokenAt (Succ p) = _

tokenGrow :: Nat -> Nat -> Token
tokenGrow y Zero = tokenAt y
tokenGrow y (Succ n) = tokenGrow (Succ y) n

-- A call that would loop through a definition whose call of the hole's
-- definition passes a variable of a case on its parameter, which is not
-- smaller than the parameter: tokenSame x is not a fit of tokenTwo x (Succ n) = _.
tokenTwo :: Nat -> Nat -> Token
tokenTwo _ Zero = Token
tokenTwo x (Succ n) = _

tokenSame :: Nat -> Token
tokenSame k = case k of
    j -> tokenTwo j (Succ Zero)

-- A hole of a foreach type: the fit is a lambda, and the lambda of an
-- application that ends in its binders is the application without them, as
-- lengthAppend for \xs ys -> lengthAppend xs ys.
appendLaw :: forall a. foreach (xs :: List a) -> foreach (ys :: List a) -> size (xs ++ ys) :~: plus (size xs) (size ys)
appendLaw = _

-- A lambda whose body splits on its binder, with the induction hypothesis
-- minSizeSucc m1.
minSizeSucc :: foreach (m :: Nat) -> minSize m ('Succ m) :~: m
minSizeSucc = _

-- Local variables of dependent function types: the fit applies them.
composeLocal :: forall a (b :: a -> Type) (c :: a -> Type). (foreach (x :: a) -> b x -> c x) -> (foreach (x :: a) -> b x) -> foreach (x :: a) -> c x
composeLocal g f x = _

-- The decision of an implication: each fit has a lambda inside an argument.
decImp :: Dec p -> Dec q -> Dec (p -> q)
decImp (No notP) _ = _
decImp (Yes _) (Yes q) = _
decImp (Yes p) (No notQ) = _

-- A dependent pair whose witness only its second component fixes: a type
-- constructor of an argument of a local function (Sigma of k) is relevant,
-- and the witness x is a variable of the scope.
curryPair :: forall a (p :: a -> Type) r. (Sigma a p -> r) -> foreach (x :: a) -> p x -> r
curryPair k x px = _

composePair :: forall a (b :: a -> Type) d. (Sigma a b -> d) -> (foreach (x :: a) -> b x) -> foreach (x :: a) -> d
composePair g f x = _

-- A hypothesis of a dependent function type: the definition's type
-- translates, so the hole has the induction hypothesis, and the recursive
-- call passes the hypothesis on.
mapList :: (a -> b) -> List a -> List b
mapList _ [] = []
mapList f (x : xs) = f x : mapList f xs

mapListEq :: forall a b (f :: a -> b) (g :: a -> b). (foreach (x :: a) -> f x :~: g x) -> foreach (xs :: List a) -> mapList f xs :~: mapList g xs
mapListEq _ [] = Refl
mapListEq eq (x : xs) = _

-- A negation whose argument has two constructors: the lambda splits on it.
decEither :: Dec p -> Dec q -> Dec (Either p q)
decEither (Yes p) _ = Yes (Left p)
decEither (No _) (Yes q) = Yes (Right q)
decEither (No notP) (No notQ) = _

-- A witness that an equality argument fixes: Same (plus n 'Zero) Refl.
data Same (x :: Nat) where
    Same :: foreach (y :: Nat) -> x :~: y -> Same x

sameOf :: foreach (n :: Nat) -> Same (plus n 'Zero)
sameOf n = _

-- Functions as the witnesses of the dependent fields of a record.
data Iso a b where
    MkIso
        :: foreach (to :: a -> b)
        -> foreach (from :: b -> a)
        -> (foreach (x :: a) -> from (to x) :~: x)
        -> (foreach (y :: b) -> to (from y) :~: y)
        -> Iso a b

flipBool :: Bool -> Bool
flipBool True = False
flipBool False = True

flipBoolTwice :: foreach (b :: Bool) -> flipBool (flipBool b) :~: b
flipBoolTwice True = Refl
flipBoolTwice False = Refl

flipIso :: Iso Bool Bool
flipIso = _

-- A section of the equality: Elem x [] is Any ((:~:) x) [], which has no
-- value. The search knows the fields of a constructor only from a candidate,
-- so the module imports Here and There.
notElemNil :: forall a (x :: a). Elem x [] -> Void
notElemNil = _
