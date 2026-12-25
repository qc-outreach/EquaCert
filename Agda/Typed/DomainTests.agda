{-# OPTIONS --safe #-}
-- The Category CNOT, Proposition B.13 (Inv.3).
module Typed.DomainTests where

open import Typed.CNOT.Source
open import Typed.CNOT.Dagger using (dagger ; reverse-ok)
open import Typed.CNOT.Faithful using (_≋_)
open import Typed.CNOT.Sound using (correct)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (sym)
open C using (Circuit ; id ; box ; _▷_ ; _⊗_)

-- Composition runs from left to right. The test is on the input of U.
domain : Circuit n m → Circuit n n
domain U = U ▷ dagger U

-- A domain test either fails or returns exactly its argument.
test-at : (U : Circuit n m) (x : Bits n) →
          (eval (domain U) x ≡ nothing) ⊎ (eval (domain U) x ≡ just x)
test-at U x with eval U x in p
... | nothing = inj₁ refl
... | just y  = inj₂ (reverse-ok U x y p)

-- Only the input widths have to agree.
inv₃ : (U : Circuit n m) (V : Circuit n k) →
       lift 0 (domain U ▷ domain V) ≋ lift 0 (domain V ▷ domain U)
inv₃ U V = proj₁ (correct (domain U ▷ domain V) (domain V ▷ domain U)) agree
  where
    agree : (domain U ▷ domain V) ≃ (domain V ▷ domain U)
    agree x with test-at U x | test-at V x
    ... | inj₁ p | inj₁ q rewrite p | q = refl
    ... | inj₁ p | inj₂ q rewrite q | p = refl
    ... | inj₂ p | inj₁ q rewrite p | q = refl
    ... | inj₂ p | inj₂ q rewrite p | q = sym p

module Regression where
  -- Same two inputs, but one output on the left and none on the right.
  first : Circuit 2 1
  first = box assertion ⊗ id

  both : Circuit 2 0
  both = box assertion ⊗ box assertion

  keep : eval (domain first ▷ domain both) (true ∷ true ∷ []) ≡ just (true ∷ true ∷ [])
  keep = refl

  fail-second : eval (domain first ▷ domain both) (true ∷ false ∷ []) ≡ nothing
  fail-second = refl

  fail-first : eval (domain both ▷ domain first) (true ∷ false ∷ []) ≡ nothing
  fail-first = refl

  fail-both : eval (domain first ▷ domain both) (false ∷ true ∷ []) ≡ nothing
  fail-both = refl

  empty : eval (domain (box prep) ▷ domain id) [] ≡ just []
  empty = refl
