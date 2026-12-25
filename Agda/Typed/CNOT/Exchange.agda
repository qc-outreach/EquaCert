{-# OPTIONS --safe #-}
-- Build the four-block exchange in DInv.4 using adjacent SWAPs.
module Typed.CNOT.Exchange where

open import Typed.CNOT.Source
open import Typed.CNOT.Dagger using (dagger)
open import Typed.CNOT.WireMove using (insert ; insert-ok ; empty ; empty-ok)
open import Typed.CNOT.Regroup
open import Data.Vec.Base using (_++_)
open C using (Circuit ; id ; _▷_ ; _⊗_)

-- Move the tail of the first block behind the second block, then
-- insert its leading wire just before the tail.
swap-blocks : ∀ i j → Circuit (i + j) (j + i)
swap-blocks zero j = empty j
swap-blocks (suc i) j = (id {1} ⊗ swap-blocks i j) ▷ insert j i

swap-ok : (x : Bits i) (y : Bits j) →
  eval (swap-blocks i j) (x ++ y) ≡ just (y ++ x)
swap-ok [] y = empty-ok y
swap-ok {suc i} {j} (b ∷ x) y
  rewrite both-ok (id {1}) (swap-blocks i j) (b ∷ []) (x ++ y) refl (swap-ok x y)
  = insert-ok b y x

private
  -- In b + (c + d), swap b and c and leave d alone.
  shift : ∀ b c d → Circuit (b + (c + d)) (c + (b + d))
  shift b c d = dagger (regroup b c d) ▷ (swap-blocks b c ⊗ id {d}) ▷ regroup c b d

  shift-ok : (y : Bits j) (z : Bits k) (w : Bits l) →
    eval (shift j k l) (y ++ (z ++ w)) ≡ just (z ++ (y ++ w))
  shift-ok {j} {k} {l} y z w rewrite ungroup-ok y z w
    | both-ok (swap-blocks j k) (id {l}) (y ++ z) w (swap-ok y z) refl
    = regroup-ok z y w

-- This is the exchange composite on p. 262, with explicit brackets.
exchange : ∀ a b c d → Circuit ((a + b) + (c + d)) ((a + c) + (b + d))
exchange a b c d =
  regroup a b (c + d) ▷ (id {a} ⊗ shift b c d) ▷ dagger (regroup a c (b + d))

exchange-ok : (x : Bits i) (y : Bits j) (z : Bits k) (w : Bits l) →
  eval (exchange i j k l) ((x ++ y) ++ (z ++ w)) ≡ just ((x ++ z) ++ (y ++ w))
exchange-ok {i} {j} {k} {l} x y z w rewrite regroup-ok x y (z ++ w)
  | both-ok (id {i}) (shift j k l) x (y ++ (z ++ w)) refl (shift-ok y z w)
  = ungroup-ok x z (y ++ w)
