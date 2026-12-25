{-# OPTIONS --safe #-}
-- Lemma C.21, specialised to the interpretation of CNOT on bit strings.
module Typed.GraphRecovery where

open import Typed.CNOT.Source
open import Typed.CNOT.Exchange using (swap-blocks ; swap-ok)
open import Typed.CNOT.Dagger using (dagger ; reverse-ok ; forward-ok)
open import Typed.UniqueInverse using (PartialInverse ; exists-inverse)
open import Data.Maybe.Base using (Maybe ; map)
open import Data.Product.Base using (proj₁ ; proj₂)
open import Data.Vec.Base using (_++_)
open import Relation.Binary.PropositionalEquality using (sym ; trans)
open C using (Circuit ; id ; box ; _▷_ ; _⊗_)

-- Maps are semantic data. Neither f nor g is given as a source circuit.
Converse : B.Map n m → B.Map m n → Set
Converse {n} {m} f g = (x : Bits n) (y : Bits m) →
  (f x ≡ just y → g y ≡ just x) × (g y ≡ just x → f x ≡ just y)

retain : Bits n → Maybe (Bits m) → Maybe (Bits (n + m))
retain x = map (x ++_)

GraphOf : B.Map n m → Circuit n (n + m) → Set
GraphOf f U = ∀ x → eval U x ≡ retain x (f x)

-- U produces (x,y). Swap to (y,x), then reverse the graph of g.
recover : Circuit n (n + m) → Circuit m (m + n) → Circuit n m
recover {n} {m} U V = U ▷ swap-blocks n m ▷ dagger V

forward : (f : B.Map n m) (g : B.Map m n) → Converse f g →
  (U : Circuit n (n + m)) (V : Circuit m (m + n)) →
  GraphOf f U → GraphOf g V → eval (recover U V) B.∼ f
forward f g inv U V left right x rewrite left x with f x in p
... | nothing = refl
... | just y rewrite swap-ok x y =
  reverse-ok V y (y ++ x) (trans (right y) (cong (retain y) (proj₁ (inv x y) p)))

-- The reverse implication in Converse rules out extra outputs of g.
backward : (f : B.Map n m) (g : B.Map m n) → Converse f g →
  (W : Circuit n m) → eval W B.∼ f → eval (dagger W) B.∼ g
backward f g inv W eq y with g y in p
... | just x = reverse-ok W x y (trans (eq x) (proj₂ (inv x y) p))
... | nothing with eval (dagger W) y in q
...   | nothing = refl
...   | just x with trans (sym p) (proj₁ (inv x y) (trans (sym (eq x)) (forward-ok W x y q)))
...     | ()

graph-recovery : (f : B.Map n m) (g : B.Map m n) → Converse f g →
  (U : Circuit n (n + m)) (V : Circuit m (m + n)) → GraphOf f U → GraphOf g V →
  Σ (Circuit n m) λ W → (eval W B.∼ f) × (eval (dagger W) B.∼ g) × PartialInverse W (dagger W)
graph-recovery f g inv U V left right =
  W , ok , backward f g inv W ok , exists-inverse W
  where
    W = recover U V
    ok = forward f g inv U V left right

module Regression where
  open import Typed.CNOT.SourceCopy using (copy)
  open import Typed.DomainTests using (domain)
  open import Typed.Latch as L using ()
  open import Relation.Nullary using (¬_)

  -- f sends x to (1,x). Its inverse is undefined on (0,x).
  f : B.Map 1 2
  f x = just (true ∷ x)

  g : B.Map 2 1
  g (true ∷ x) = just x
  g (false ∷ x) = nothing

  flip : Converse f g
  flip x (true ∷ y) = (λ { refl → refl }) , (λ { refl → refl })
  flip x (false ∷ y) = (λ ()) , (λ ())

  U : Circuit 1 3
  U = copy 1 ▷ (id {1} ⊗ box prep ⊗ id {1})

  V : Circuit 2 3
  V = domain (box assertion) ⊗ copy 1

  left : GraphOf f U
  left (false ∷ []) = refl
  left (true ∷ []) = refl

  right : GraphOf g V
  right (false ∷ x) = refl
  right (true ∷ false ∷ []) = refl
  right (true ∷ true ∷ []) = refl

  all-inputs : eval (recover U V) B.∼ f
  all-inputs = forward f g flip U V left right

  inverse : eval (dagger (recover U V)) B.∼ g
  inverse = backward f g flip (recover U V) all-inputs

  -- On input 0 the graph emits 010. The other graph expects 100.
  ordered : eval (recover U V) (false ∷ []) ≡ just (true ∷ false ∷ [])
  ordered = refl

  without-swap : eval (U ▷ dagger V) (false ∷ []) ≡ nothing
  without-swap = refl

  outside-image : eval (dagger (recover U V)) (false ∷ true ∷ []) ≡ nothing
  outside-image = refl

  test-one : Circuit 1 1
  test-one = domain (box assertion)

  to-empty : eval (recover test-one (box prep)) (true ∷ []) ≡ just []
  to-empty = refl

  fails : eval (recover test-one (box prep)) (false ∷ []) ≡ nothing
  fails = refl

  from-empty : eval (dagger (recover test-one (box prep))) [] ≡ just (true ∷ [])
  from-empty = refl

  empty-graph : eval (recover L.Regression.zero-failure L.Regression.zero-failure) [] ≡ nothing
  empty-graph = refl

  -- The identity only agrees with this test on the test's domain.
  extra-point : ¬ Converse (eval test-one) (eval id)
  extra-point p with proj₂ (p (false ∷ []) (false ∷ [])) refl
  ... | ()
