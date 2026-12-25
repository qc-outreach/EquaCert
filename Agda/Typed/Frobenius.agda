{-# OPTIONS --safe #-}
-- The Category CNOT, Lemmas B.6 and B.7 (DInv.2 and DInv.3).
module Typed.Frobenius where

open import Typed.CNOT.Source
open import Typed.CNOT.SourceCopy
open import Typed.CNOT.Regroup
open import Typed.CNOT.Dagger using (dagger)
open import Typed.CNOT.Faithful using (_≋_)
open import Typed.CNOT.Sound using (correct)
open import Typed.CNOT.Routing using (blocks ; both)
open import Data.Product.Base using (proj₁)
open import Data.Vec.Base using (_++_)
open import Relation.Binary.PropositionalEquality using (sym)
open C using (Circuit ; id ; _▷_ ; _⊗_)

-- Both ways of duplicating a second time yield x ++ (x ++ x).
coassoc : ∀ n →
  lift 0 (copy n ▷ (copy n ⊗ id {n}) ▷ regroup n n n) ≋
  lift 0 (copy n ▷ (id {n} ⊗ copy n))
coassoc n = proj₁ (correct lhs rhs) agree
  where
    lhs = copy n ▷ (copy n ⊗ id {n}) ▷ regroup n n n
    rhs = copy n ▷ (id {n} ⊗ copy n)
    agree : lhs ≃ rhs
    agree x rewrite copy-ok x
      | both-ok (copy n) (id {n}) x x (copy-ok x) refl
      | both-ok (id {n}) (copy n) x x refl (copy-ok x)
      = regroup-ok x x x

-- Each route takes two n-bit blocks to two n-bit blocks.
-- The middle route first merges the registers and then copies.
copy-first copy-second middle : ∀ n → Circuit (n + n) (n + n)
copy-first n = (copy n ⊗ id {n}) ▷ regroup n n n ▷ (id {n} ⊗ merge n)
copy-second n = (id {n} ⊗ copy n) ▷ dagger (regroup n n n) ▷ (merge n ⊗ id {n})
middle n = merge n ▷ copy n

-- Case split on the common merge. On failure each path fails.
-- On success merge-only identifies both inputs and the output.
frobenius-first : ∀ n → lift 0 (copy-first n) ≋ lift 0 (middle n)
frobenius-first n = proj₁ (correct (copy-first n) (middle n)) (blocks n n agree)
  where
    agree : (x y : Bits n) →
      eval (copy-first n) (x ++ y) ≡ eval (middle n) (x ++ y)
    agree x y rewrite both-ok (copy n) (id {n}) x y (copy-ok x) refl
      | regroup-ok x x y | both just (eval (merge n)) x (x ++ y)
      with eval (merge n) (x ++ y) in p
    ... | nothing = refl
    ... | just z with merge-only x y z p
    ...   | refl , refl = sym (copy-ok x)

frobenius-second : ∀ n → lift 0 (copy-second n) ≋ lift 0 (middle n)
frobenius-second n = proj₁ (correct (copy-second n) (middle n)) (blocks n n agree)
  where
    agree : (x y : Bits n) →
      eval (copy-second n) (x ++ y) ≡ eval (middle n) (x ++ y)
    agree x y rewrite both-ok (id {n}) (copy n) x y refl (copy-ok y)
      | ungroup-ok x y y | both (eval (merge n)) just (x ++ y) y
      with eval (merge n) (x ++ y) in p
    ... | nothing = refl
    ... | just z with merge-only x y z p
    ...   | refl , refl = sym (copy-ok x)

module Regression where
  -- Two equal non-palindromic blocks detect a misplaced wire.
  pair : Bits 4
  pair = true ∷ false ∷ true ∷ false ∷ []

  same-first : eval (copy-first 2) pair ≡ just pair
  same-first = refl

  same-second : eval (copy-second 2) pair ≡ just pair
  same-second = refl

  unequal-first : eval (copy-first 1) (false ∷ true ∷ []) ≡ nothing
  unequal-first = refl

  unequal-second : eval (copy-second 1) (true ∷ false ∷ []) ≡ nothing
  unequal-second = refl

  empty : eval (copy-first 0 ▷ copy-second 0) [] ≡ just []
  empty = refl

  mixed-width : eval (regroup 1 0 2) (true ∷ false ∷ false ∷ []) ≡ just (true ∷ false ∷ false ∷ [])
  mixed-width = refl
