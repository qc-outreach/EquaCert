{-# OPTIONS --safe #-}
module Typed.CNOT.Dagger where

open import Typed.CNOT.Source
open import Data.Vec.Base using (take ; drop)
import Relation.Binary.PropositionalEquality as E

-- Reversing a circuit exchanges preparation with an assertion.
-- A parallel composition keeps its wire order.
dagger : C.Circuit n m → C.Circuit m n
dagger C.id = C.id
dagger (C.box prep) = C.box assertion
dagger (C.box assertion) = C.box prep
dagger (C.box cx) = C.box cx
dagger (C.box swap) = C.box swap
dagger (F C.▷ G′) = dagger G′ C.▷ dagger F
dagger (F C.⊗ G′) = dagger F C.⊗ dagger G′

involutive : (U : C.Circuit n m) → dagger (dagger U) ≡ U
involutive C.id = refl
involutive (C.box prep) = refl
involutive (C.box assertion) = refl
involutive (C.box cx) = refl
involutive (C.box swap) = refl
involutive (F C.▷ G′) = cong₂ C._▷_ (involutive F) (involutive G′)
involutive (F C.⊗ G′) = cong₂ C._⊗_ (involutive F) (involutive G′)

-- Success is essential: a failed assertion has no output to reverse.
reverse-ok : (U : C.Circuit n m) (x : Bits n) (y : Bits m) →
             eval U x ≡ just y → eval (dagger U) y ≡ just x
reverse-ok C.id x _ refl = refl
reverse-ok (C.box prep) [] _ refl = refl
reverse-ok (C.box assertion) (false ∷ []) _ ()
reverse-ok (C.box assertion) (true ∷ []) _ refl = refl
reverse-ok (C.box cx) (false ∷ false ∷ []) _ refl = refl
reverse-ok (C.box cx) (false ∷ true ∷ []) _ refl = refl
reverse-ok (C.box cx) (true ∷ false ∷ []) _ refl = refl
reverse-ok (C.box cx) (true ∷ true ∷ []) _ refl = refl
reverse-ok (C.box swap) (a ∷ b ∷ []) _ refl = refl
reverse-ok (F C.▷ G′) x y ok with sequence F G′ x y ok
... | z , p , q rewrite reverse-ok G′ z y q = reverse-ok F x z p
reverse-ok (C._⊗_ {m = i} {p = k} F G′) x y ok
  with parallel F G′ (take i x) (drop i x) y (E.trans (cong (eval (F C.⊗ G′)) (B.reassemble i k x)) ok)
... | u , w , p , q , refl =
  E.trans (both-ok (dagger F) (dagger G′) u w
           (reverse-ok F (take i x) u p) (reverse-ok G′ (drop i x) w q))
          (cong just (B.reassemble i k x))

forward-ok : (U : C.Circuit n m) (x : Bits n) (y : Bits m) →
             eval (dagger U) y ≡ just x → eval U x ≡ just y
forward-ok U x y ok with reverse-ok (dagger U) y x ok
... | p rewrite involutive U = p
