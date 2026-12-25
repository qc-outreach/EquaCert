{-# OPTIONS --safe #-}
-- Restriction order and binary meets in The Category CNOT, pp. 260, 262.
module Typed.Meets where

open import Typed.CNOT.Source
open import Typed.CNOT.SourceCopy
open import Typed.CNOT.Dagger using (reverse-ok)
open import Typed.CNOT.Faithful using (_≋_)
open import Typed.CNOT.Sound using (correct ; sound)
open import Typed.DomainTests using (domain)
open import Data.Product.Base using (proj₁ ; proj₂)
open import Data.Vec.Base using (_++_)
open import Relation.Binary.PropositionalEquality using (sym ; trans)
open C using (Circuit ; id ; box ; _▷_ ; _⊗_)

-- Use the paper's derivable order, then prove its meaning on bit strings.
infix 4 _⊑_
_⊑_ : Circuit n m → Circuit n m → Set
U ⊑ V = lift 0 U ≋ lift 0 (domain U ▷ V)

Extends : Circuit n m → Circuit n m → Set
Extends {n} {m} V U = (x : Bits n) (y : Bits m) →
                      eval U x ≡ just y → eval V x ≡ just y

private
  domain-ok : (U : Circuit n m) (x : Bits n) (y : Bits m) →
              eval U x ≡ just y → eval (domain U) x ≡ just x
  domain-ok U x y p rewrite p = reverse-ok U x y p

extends : (U V : Circuit n m) → U ⊑ V → Extends V U
extends U V h x y p = run
  where
    result : eval (domain U ▷ V) x ≡ just y
    result = trans (sym (sound U (domain U ▷ V) h x)) p

    run : eval V x ≡ just y
    run with result
    ... | q rewrite domain-ok U x y p = q

below : (U V : Circuit n m) → Extends V U → U ⊑ V
below U V h = proj₁ (correct U (domain U ▷ V)) agree
  where
    agree : U ≃ (domain U ▷ V)
    agree x with eval U x in p
    ... | nothing = refl
    ... | just y rewrite reverse-ok U x y p = sym (h x y p)

-- Duplicate the input, run the two circuits independently and require
-- that both results exist and agree.
meet : Circuit n m → Circuit n m → Circuit n m
meet {n} {m} U V = copy n ▷ (U ⊗ V) ▷ merge m

meet-intro : (U V : Circuit n m) (x : Bits n) (y : Bits m) →
  eval U x ≡ just y → eval V x ≡ just y → eval (meet U V) x ≡ just y
meet-intro U V x y p q rewrite copy-ok x | both-ok U V x x p q = merge-ok y

meet-elim : (U V : Circuit n m) (x : Bits n) (y : Bits m) →
  eval (meet U V) x ≡ just y → (eval U x ≡ just y) × (eval V x ≡ just y)
meet-elim {m = m} U V x y ok rewrite copy-ok x
  with sequence (U ⊗ V) (merge m) (x ++ x) y ok
... | pair , ran , merged with parallel U V x x pair ran
...   | u , v , p , q , refl with merge-only u v y merged
...     | refl , refl = p , q

-- The two inequalities and the greatest-lower-bound property use
-- derivations in the named-control calculus throughout.
lower : (U V : Circuit n m) → (meet U V ⊑ U) × (meet U V ⊑ V)
lower U V = below (meet U V) U (λ x y p → proj₁ (meet-elim U V x y p)) ,
            below (meet U V) V (λ x y p → proj₂ (meet-elim U V x y p))

greatest : (W U V : Circuit n m) → W ⊑ U → W ⊑ V → W ⊑ meet U V
greatest W U V h k = below W (meet U V) λ x y p →
  meet-intro U V x y (extends W U h x y p) (extends W V k x y p)

universal : (W U V : Circuit n m) →
  (W ⊑ meet U V → (W ⊑ U) × (W ⊑ V)) ×
  ((W ⊑ U) × (W ⊑ V) → W ⊑ meet U V)
universal W U V = (λ h → below W U (λ x y p → proj₁ (common h x y p)) ,
                         below W V (λ x y p → proj₂ (common h x y p))) ,
                  (λ h → greatest W U V (proj₁ h) (proj₂ h))
  where
    common : W ⊑ meet U V → ∀ x y → eval W x ≡ just y →
             (eval U x ≡ just y) × (eval V x ≡ just y)
    common h x y p = meet-elim U V x y (extends W (meet U V) h x y p)

module Regression where
  open import Relation.Nullary using (¬_)

  same : eval (meet id (box swap)) (true ∷ true ∷ []) ≡ just (true ∷ true ∷ [])
  same = refl

  disagree : eval (meet id (box swap)) (false ∷ true ∷ []) ≡ nothing
  disagree = refl

  check-one = domain (box assertion)

  left-fails : eval (meet check-one id) (false ∷ []) ≡ nothing
  left-fails = refl

  right-fails : eval (meet id check-one) (false ∷ []) ≡ nothing
  right-fails = refl

  scalar : eval (meet id id) [] ≡ just []
  scalar = refl

  width-change : eval (meet (box assertion) (box assertion)) (true ∷ []) ≡ just []
  width-change = refl

  -- The restriction to input 1 is below identity.
  restricted : check-one ⊑ id
  restricted = below check-one id keeps
    where
      keeps : Extends id check-one
      keeps (false ∷ []) _ ()
      keeps (true ∷ []) _ refl = refl

  -- A total circuit is not below a test which can reject its input.
  strict : ¬ (id ⊑ check-one)
  strict h with extends id check-one h (false ∷ []) (false ∷ []) refl
  ... | ()
