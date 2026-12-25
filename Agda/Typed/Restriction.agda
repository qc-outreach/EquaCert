{-# OPTIONS --safe #-}
-- The Category CNOT, Definition 2.1, p. 260. Composition is left to right.
module Typed.Restriction where

open import Typed.CNOT.Source
open import Typed.GraphInverse using (inv₂ ; dagger-cong ; reverse-ok)
open import Typed.DomainTests using (domain ; inv₃ ; test-at)
open import Typed.CNOT.Faithful using (_≋_ ; module D)
open import Typed.CNOT.Sound using (correct ; sound)
open import Data.Product.Base using (proj₁)
open C using (Circuit ; id ; box ; _▷_ ; _⊗_)

-- The operation is well defined on derivable equivalence classes.
domain-cong : (U V : Circuit n m) → lift 0 U ≋ lift 0 V →
              lift 0 (domain U) ≋ lift 0 (domain V)
domain-cong U V h = D.seq h (dagger-cong U V h)

-- R.1 and R.2 are the inverse laws already derived in 12b and 12c.
restrict₁ : (U : Circuit n m) → lift 0 (domain U ▷ U) ≋ lift 0 U
restrict₁ U = D.trans D.assoc (inv₂ U)

restrict₂ : (U : Circuit n m) (V : Circuit n k) →
            lift 0 (domain U ▷ domain V) ≋ lift 0 (domain V ▷ domain U)
restrict₂ = inv₃

-- R.3. Test V before U. The composite is defined on precisely the
-- intersection of the two domains. R.2 gives the printed order.
restrict₃ : (U : Circuit n m) (V : Circuit n k) →
  lift 0 (domain (domain V ▷ U)) ≋ lift 0 (domain U ▷ domain V)
restrict₃ U V = D.trans (proj₁ (correct (domain T) (domain V ▷ domain U)) agree)
                        (restrict₂ V U)
  where
    T = domain V ▷ U

    agree : domain T ≃ (domain V ▷ domain U)
    agree x with test-at V x
    ... | inj₁ q rewrite q = refl
    ... | inj₂ q rewrite q with eval U x in p
    ...   | nothing = refl
    ...   | just y rewrite reverse-ok U x y p = reverse-ok (domain V) x x q

-- R.4. The second test acts on U's output. Moving it to the input
-- therefore requires the domain of the composite.
restrict₄ : (U : Circuit n m) (V : Circuit m k) →
  lift 0 (U ▷ domain V) ≋ lift 0 (domain (U ▷ V) ▷ U)
restrict₄ U V = proj₁ (correct (U ▷ domain V) (domain (U ▷ V) ▷ U)) agree
  where
    agree : (U ▷ domain V) ≃ (domain (U ▷ V) ▷ U)
    agree x with eval U x in p
    ... | nothing = refl
    ... | just y with eval V y in q
    ...   | nothing = refl
    ...   | just z rewrite reverse-ok V y z q | reverse-ok U x y p | p = refl

module Regression where
  open import Relation.Nullary using (¬_)

  test-first : Circuit 2 1
  test-first = box assertion ⊗ id

  -- R.3 tests the domains of a zero-output circuit and a one-output
  -- circuit. They need no common choice of output width.
  test-both : Circuit 2 0
  test-both = box assertion ⊗ box assertion

  intersection : eval (domain (domain test-first ▷ test-both)) (true ∷ true ∷ [])
                 ≡ just (true ∷ true ∷ [])
  intersection = refl

  rejected-first : eval (domain (domain test-first ▷ test-both)) (false ∷ true ∷ [])
                   ≡ nothing
  rejected-first = refl

  rejected-second : eval (domain (domain test-first ▷ test-both)) (true ∷ false ∷ [])
                    ≡ nothing
  rejected-second = refl

  empty : eval (domain (box prep ▷ box assertion)) [] ≡ just []
  empty = refl

  -- SWAP changes 01 into 10, so testing its first output succeeds.
  pulled-back : eval (domain (box swap ▷ test-first) ▷ box swap) (false ∷ true ∷ [])
                ≡ just (true ∷ false ∷ [])
  pulled-back = refl

  -- Moving the test unchanged to the input would reject the same pair.
  cannot-slide : ¬ (lift 0 (box swap ▷ domain test-first) ≋
                    lift 0 (domain test-first ▷ box swap))
  cannot-slide p with sound (box swap ▷ domain test-first) (domain test-first ▷ box swap)
                       p (false ∷ true ∷ [])
  ... | ()
