{-# OPTIONS --safe #-}
-- The Category CNOT, Definition B.9, Lemma B.10 and Proposition B.12.
module Typed.Latch where

open import Typed.CNOT.Source
open import Typed.CNOT.SourceCopy
open import Typed.CNOT.Dagger using (reverse-ok)
open import Typed.DomainTests using (domain ; test-at ; inv₃)
open import Typed.CNOT.Faithful using (_≋_ ; module D)
open import Typed.CNOT.Sound using (correct ; sound)
open import Data.Product.Base using (proj₁ ; proj₂)
open import Data.Vec.Base using (_++_)
open import Relation.Binary.PropositionalEquality using (sym ; trans)
open C using (Circuit ; id ; box ; _▷_ ; _⊗_)

-- Keep one copy of the input and run E on the other. The merge
-- accepts only if both blocks agree.
latch : Circuit n n → Circuit n n
latch {n} E = copy n ▷ (E ⊗ id {n}) ▷ merge n

Latchable : Circuit n n → Set
Latchable E = lift 0 E ≋ lift 0 (latch E)

Fixes : Circuit n n → Set
Fixes {n} E = (x y : Bits n) → eval E x ≡ just y → y ≡ x

private
  on-success : (E : Circuit n n) (x y : Bits n) → eval E x ≡ just y →
               eval (latch E) x ≡ eval (merge n) (y ++ x)
  on-success {n} E x y p rewrite copy-ok x | both-ok E (id {n}) x x p refl = refl

fixes : (E : Circuit n n) → Latchable E → Fixes E
fixes E h x y p = sym (proj₂ (merge-only y x y ok))
  where
    ok = trans (sym (on-success E x y p)) (trans (sym (sound E (latch E) h x)) p)

latchable : (E : Circuit n n) → Fixes E → Latchable E
latchable E f = proj₁ (correct E (latch E)) agree
  where
    agree : E ≃ latch E
    agree x rewrite copy-ok x | B.first x x | B.second x x with eval E x in p
    ... | nothing = refl
    ... | just y with f x y p
    ...   | refl = sym (merge-ok x)

-- B.12. This direction needs only the semantic test lemma from 12c.
domain-latchable : (U : Circuit n m) → Latchable (domain U)
domain-latchable U = latchable (domain U) fixed
  where
    fixed : Fixes (domain U)
    fixed x y p with test-at U x
    ... | inj₂ q = choose (trans (sym p) q)
    ... | inj₁ q with trans (sym p) q
    ...   | ()

-- Every latchable endomorphism is derivably its own domain test.
as-domain : (E : Circuit n n) → Latchable E → lift 0 E ≋ lift 0 (domain E)
as-domain E h = proj₁ (correct E (domain E)) agree
  where
    agree : E ≃ domain E
    agree x with eval E x in p
    ... | nothing = refl
    ... | just y with fixes E h x y p
    ...   | refl = sym (reverse-ok E x x p)

-- B.10. Commutation now follows directly from Inv.3, which was
-- checked without using any latch laws.
commute : (E F : Circuit n n) → Latchable E → Latchable F →
          lift 0 (E ▷ F) ≋ lift 0 (F ▷ E)
commute E F h k = D.trans (D.seq e f) (D.trans (inv₃ E F) (D.sym (D.seq f e)))
  where
    e = as-domain E h
    f = as-domain F k

idempotent : (E : Circuit n n) → Latchable E → lift 0 (E ▷ E) ≋ lift 0 E
idempotent E h = proj₁ (correct (E ▷ E) E) agree
  where
    agree : (E ▷ E) ≃ E
    agree x with eval E x in p
    ... | nothing = refl
    ... | just y with fixes E h x y p
    ...   | refl = p

module Regression where
  open import Relation.Nullary using (¬_)

  keep : eval (latch (domain (box assertion))) (true ∷ []) ≡ just (true ∷ [])
  keep = refl

  fail : eval (latch (domain (box assertion))) (false ∷ []) ≡ nothing
  fail = refl

  empty : eval (latch id) [] ≡ just []
  empty = refl

  -- Two prepared ones turn into 10. Testing both wires must fail,
  -- even though the external register has width zero.
  zero-failure : Circuit 0 0
  zero-failure = (box prep ⊗ box prep) ▷ box cx ▷ (box assertion ⊗ box assertion)

  empty-fail : eval (latch zero-failure) [] ≡ nothing
  empty-fail = refl

  mismatch : eval (latch (box swap)) (false ∷ true ∷ []) ≡ nothing
  mismatch = refl

  swap-not-latchable : ¬ Latchable (box swap)
  swap-not-latchable h with fixes (box swap) h (false ∷ true ∷ []) (true ∷ false ∷ []) refl
  ... | ()
