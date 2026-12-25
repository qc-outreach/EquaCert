{-# OPTIONS --safe #-}
-- The Category CNOT, observation after Theorem 2.4 (p. 261).
module Typed.Idempotents where

open import Typed.CNOT.Source
open import Typed.CNOT.Faithful using (_≋_ ; module D)
open import Typed.DomainTests using (domain)
open import Typed.Latch using (latch ; Latchable ; domain-latchable ; as-domain)
open import Typed.Restriction using (domain-cong ; restrict₁ ; restrict₄)
open C using (Circuit ; id ; box ; _▷_)

Idempotent : Circuit n n → Set
Idempotent E = lift 0 (E ▷ E) ≋ lift 0 E

Restriction : Circuit n n → Set
Restriction E = lift 0 E ≋ lift 0 (domain E)

-- There are two reductions of E followed by its domain test.
-- R.4 and R.1 reduce it to E. Reassociation and E E = E reduce
-- it to the domain test. This argument uses only derivations.
own-domain : (E : Circuit n n) → Idempotent E → Restriction E
own-domain E p = D.trans (D.sym to-E) to-domain
  where
    to-E : lift 0 (E ▷ domain E) ≋ lift 0 E
    to-E = D.trans (restrict₄ E E)
             (D.trans (D.seq (domain-cong (E ▷ E) E p) D.refl) (restrict₁ E))

    to-domain : lift 0 (E ▷ domain E) ≋ lift 0 (domain E)
    to-domain = D.trans (D.sym D.assoc) (D.seq p D.refl)

repeat-test : (E : Circuit n n) → Restriction E → Idempotent E
repeat-test E h = D.trans (D.seq h D.refl) (restrict₁ E)

private
  latch-cong : (E F : Circuit n n) → lift 0 E ≋ lift 0 F →
               lift 0 (latch E) ≋ lift 0 (latch F)
  latch-cong E F h = D.seq D.refl (D.seq (D.par h D.refl) D.refl)

-- Transfer B.12 across E = D(E), including the occurrence inside the latch.
latch-test : (E : Circuit n n) → Restriction E → Latchable E
latch-test E h = D.trans h
  (D.trans (domain-latchable E) (D.sym (latch-cong E (domain E) h)))

characterise : (E : Circuit n n) →
  ((Idempotent E → Restriction E) × (Restriction E → Idempotent E)) ×
  ((Restriction E → Latchable E) × (Latchable E → Restriction E))
characterise E = (own-domain E , repeat-test E) , (latch-test E , as-domain E)

module Regression where
  open import Typed.CNOT.Sound using (sound)
  open import Relation.Nullary using (¬_)
  import Typed.Latch as L

  test-one = domain (box assertion)

  genuine : Idempotent test-one
  genuine = repeat-test test-one (as-domain test-one (domain-latchable (box assertion)))

  accepts : eval test-one (true ∷ []) ≡ just (true ∷ [])
  accepts = refl

  rejects : eval test-one (false ∷ []) ≡ nothing
  rejects = refl

  swap-not-idempotent : ¬ Idempotent (box swap)
  swap-not-idempotent h with sound (box swap ▷ box swap) (box swap) h
                              (false ∷ true ∷ [])
  ... | ()

  empty : Restriction (id {0})
  empty = own-domain id D.left-unit

  -- A failed scalar is also idempotent, although it never succeeds.
  empty-failure : Idempotent L.Regression.zero-failure
  empty-failure = L.idempotent L.Regression.zero-failure
                    (L.latchable L.Regression.zero-failure (λ { [] [] () }))
