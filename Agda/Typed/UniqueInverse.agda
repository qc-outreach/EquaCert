{-# OPTIONS --safe #-}
-- The Category CNOT, Definition 2.3 and the uniqueness assertion on p. 261.
module Typed.UniqueInverse where

open import Typed.CNOT.Source
open import Typed.GraphInverse using (dagger ; involutive ; reverse-ok ; forward-ok)
open import Typed.DomainTests using (domain)
open import Typed.CNOT.Faithful using (_≋_ ; module D)
open import Typed.CNOT.Sound using (correct ; sound)
open import Data.Product.Base using (proj₁ ; proj₂)
open import Relation.Binary.PropositionalEquality using (sym ; trans)
open C using (Circuit ; id ; box ; _▷_)

-- State both conditions without stipulating that V is the dagger of U.
PartialInverse : Circuit n m → Circuit m n → Set
PartialInverse U V = (lift 0 (domain U) ≋ lift 0 (U ▷ V)) ×
                     (lift 0 (domain V) ≋ lift 0 (V ▷ U))

exists-inverse : (U : Circuit n m) → PartialInverse U (dagger U)
exists-inverse U = D.refl , second
  where
    second : lift 0 (domain (dagger U)) ≋ lift 0 (dagger U ▷ U)
    second rewrite involutive U = D.refl

-- The first equation determines V on outputs of U. Applying the same
-- argument to the second equation excludes any extra successes of V.
undo-success : (U : Circuit n m) (V : Circuit m n) →
       lift 0 (domain U) ≋ lift 0 (U ▷ V) →
       (x : Bits n) (y : Bits m) → eval U x ≡ just y → eval V y ≡ just x
undo-success U V h x y p with sound (domain U) (U ▷ V) h x
... | eq rewrite p = trans (sym eq) (reverse-ok U x y p)

unique : (U : Circuit n m) (V : Circuit m n) → PartialInverse U V →
         lift 0 V ≋ lift 0 (dagger U)
unique U V (h , k) = proj₁ (correct V (dagger U)) agree
  where
    agree : V ≃ dagger U
    agree y with eval V y in p | eval (dagger U) y in q
    ... | nothing | nothing = refl
    ... | just x | _ = trans (sym (reverse-ok U x y (undo-success V U k y x p))) q
    ... | nothing | just x = trans (sym p) (undo-success U V h x y (forward-ok U x y q))

-- Any two witnesses are therefore equal in the named-control calculus.
same-inverse : (U : Circuit n m) (V W : Circuit m n) →
  PartialInverse U V → PartialInverse U W → lift 0 V ≋ lift 0 W
same-inverse U V W p q = D.trans (unique U V p) (D.sym (unique U W q))

module Regression where
  open import Typed.Latch using (as-domain ; domain-latchable)
  open import Relation.Nullary using (¬_)

  test-one : Circuit 1 1
  test-one = domain (box assertion)

  -- Identity undoes test-one on every successful input, but it also
  -- accepts 0. This satisfies just the first of the required equations.
  one-sided : lift 0 (domain test-one) ≋ lift 0 (test-one ▷ id)
  one-sided = D.trans (D.sym (as-domain test-one (domain-latchable (box assertion))))
                      (D.sym D.right-unit)

  extra-input : ¬ PartialInverse test-one id
  extra-input h with sound (domain id) (id ▷ test-one) (proj₂ h) (false ∷ [])
  ... | ()

  empty : PartialInverse (id {0}) (id {0})
  empty = exists-inverse id

  failed : eval (box assertion ▷ box prep) (false ∷ []) ≡ nothing
  failed = refl

  change-width : PartialInverse (box assertion) (box prep)
  change-width = exists-inverse (box assertion)
