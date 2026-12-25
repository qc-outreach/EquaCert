{-# OPTIONS --safe #-}
-- Reassociate three adjacent registers using only identity wires.
module Typed.CNOT.Regroup where

open import Typed.CNOT.Source
open import Typed.CNOT.Dagger using (dagger ; reverse-ok)
open import Data.Vec.Base using (_++_)
open C using (Circuit ; id ; _⊗_)

regroup : ∀ i j k → Circuit ((i + j) + k) (i + (j + k))
regroup zero j k = id
regroup (suc i) j k = id {1} ⊗ regroup i j k

regroup-ok : (x : Bits i) (y : Bits j) (z : Bits k) →
  eval (regroup i j k) ((x ++ y) ++ z) ≡ just (x ++ (y ++ z))
regroup-ok [] y z = refl
regroup-ok {suc i} {j} {k} (b ∷ x) y z =
  both-ok (id {1}) (regroup i j k) (b ∷ []) ((x ++ y) ++ z) refl (regroup-ok x y z)

ungroup-ok : (x : Bits i) (y : Bits j) (z : Bits k) →
  eval (dagger (regroup i j k)) (x ++ (y ++ z)) ≡ just ((x ++ y) ++ z)
ungroup-ok {i} {j} {k} x y z = reverse-ok (regroup i j k) _ _ (regroup-ok x y z)
