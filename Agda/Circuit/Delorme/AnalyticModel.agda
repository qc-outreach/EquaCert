{-# OPTIONS --safe --cubical-compatible #-}

-- The field declarations below are also parsed by Lean. The only
-- shared primitives are types, equality, functions, products, Booleans
-- and natural numbers. Every operation used by the adapter has laws.
module Circuit.Delorme.AnalyticModel where

open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Nat.Base using (ℕ ; suc)
open import Data.Product.Base using (_×_ ; _,_)
open import Relation.Binary.PropositionalEquality using () renaming (_≡_ to Same)

Carrier : Set₁
Carrier = Set

record AnalyticModel : Set₁ where
  field
    Label : Carrier
    Scalar : Carrier
    Two : Carrier

    zero : Scalar
    one : Scalar
    plus : Scalar → Scalar → Scalar
    times : Scalar → Scalar → Scalar
    plusAssoc : (a b c : Scalar) → Same (plus (plus a b) c) (plus a (plus b c))
    plusComm : (a b : Scalar) → Same (plus a b) (plus b a)
    plusZero : (a : Scalar) → Same (plus a zero) a
    timesAssoc : (a b c : Scalar) → Same (times (times a b) c) (times a (times b c))
    timesComm : (a b : Scalar) → Same (times a b) (times b a)
    timesOne : (a : Scalar) → Same (times a one) a
    timesZero : (a : Scalar) → Same (times a zero) zero
    distribute : (a b c : Scalar) → Same (times a (plus b c)) (plus (times a b) (times a c))

    origin : Label
    pi : Label
    add : Label → Label → Label
    neg : Label → Label
    half : Label → Label
    chi : Label → Scalar
    h : Scalar
    d : Scalar
    chiZero : Same (chi origin) one
    chiAdd : (a b : Label) → Same (chi (add a b)) (times (chi a) (chi b))
    inverse : (a : Label) → Same (add a (neg a)) origin
    double : (a : Label) → Same (add (half a) (half a)) a
    halfNeg : (a : Label) → Same (half (neg a)) (neg (half a))
    halfTurn : Same (half (add pi pi)) pi
    period : Same (chi (add pi pi)) (chi origin)
    sign : Same (times h (chi pi)) d
    normTop : Same (plus (times h h) (times h h)) one
    normBottom : Same (plus (times h h) (times d d)) one
    orthogonal : Same (plus (times h h) (times h d)) zero

    rootSign : Label → Bool
    rootPos : (a : Label) → Same (times (chi a) (chi a)) one → Same (rootSign a) false → Same (chi a) (chi origin)
    rootNeg : (a : Label) → Same (times (chi a) (chi a)) one → Same (rootSign a) true → Same (chi a) (chi pi)
    turns : ℕ → Label → Label
    turnZero : (a : Label) → Same (turns 0 a) a
    turnNext : (n : ℕ) → (a : Label) → Same (turns (suc n) a) (add (turns n a) (add pi pi))
    leftTurns : Label → Label → ℕ
    rightTurns : Label → Label → ℕ
    representatives : (a b : Label) → Same (chi a) (chi b) → Same (turns (leftTurns a b) a) (turns (rightTurns a b) b)

    entry : Two → Bool → Bool → Scalar
    mm : Two → Two → Two
    product : (f g : Two) → (i j : Bool) → Same (entry (mm f g) i j) (plus (times (entry f i false) (entry g false j)) (times (entry f i true) (entry g true j)))
    had : Two
    zGate : Label → Two
    xGate : Label → Two
    scalarGate : Label → Two
    h00 : Same (entry had false false) h
    h01 : Same (entry had false true) h
    h10 : Same (entry had true false) h
    h11 : Same (entry had true true) d
    z00 : (a : Label) → Same (entry (zGate a) false false) one
    z01 : (a : Label) → Same (entry (zGate a) false true) zero
    z10 : (a : Label) → Same (entry (zGate a) true false) zero
    z11 : (a : Label) → Same (entry (zGate a) true true) (chi a)
    p00 : (a : Label) → Same (entry (scalarGate a) false false) (times (chi a) one)
    p01 : (a : Label) → Same (entry (scalarGate a) false true) (times (chi a) zero)
    p10 : (a : Label) → Same (entry (scalarGate a) true false) (times (chi a) zero)
    p11 : (a : Label) → Same (entry (scalarGate a) true true) (times (chi a) one)
    basis : (a : Label) → Same (xGate a) (mm had (mm (zGate a) had))

    euler : Label → Label → Label → Label × Label × Label × Label
    canonical : (a b : Label) → Same (euler a (add pi pi) b) (euler (add a b) (add pi pi) (add pi pi))
    conversion : (a b c s i j k : Label) → Same (euler a b c) (s , i , j , k) →
      Same (mm (xGate a) (mm (zGate b) (xGate c))) (mm (scalarGate s) (mm (zGate i) (mm (xGate j) (zGate k))))
