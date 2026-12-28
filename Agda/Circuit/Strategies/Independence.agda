{-# OPTIONS --cubical-compatible --safe #-}

-- A label names an axiom or a whole rule schema. Deleting a label
-- removes all its instances, while structural rules remain available.
module Circuit.Strategies.Independence where

open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-0-commutativeMonoid)
open import Data.Product.Base using (_×_ ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_ ; _≢_ ; refl)
open import Relation.Nullary.Negation.Core using (¬_)
import Circuit.Typed.Diagram as D
open import Circuit.Semantics.Model using (Model ; module Interpret)
open import Circuit.Semantics.Weights using (weights)
import Circuit.Typed.Ancilla as A
import Circuit.Semantics.Partial as P

module Labels {G : ℕ → ℕ → Set} (R : D.Rule G) (Label : Set)
              (tag : ∀ {m n} {f g : D.Circuit G m n} → R f g → Label) where
  open D G

  data Without (l : Label) : Rule where
    keep : ∀ {m n} {f g : Circuit m n} (r : R f g) → tag r ≢ l → Without l f g

  data Independent (l : Label) : Set where
    witness : ∀ {m n} {f g : Circuit m n} (r : R f g) → tag r ≡ l →
              ¬ (Theory._≈_ (Without l) f g) → Independent l

  -- A countermodel needs to respect only the rules that survive deletion.
  module Separator (M : Model) (image : ∀ {m n} → G m n → Model.Hom M m n) where
    module I = Interpret M G image

    separate : ∀ {m n} {f g : Circuit m n} (r : R f g) →
               I.Valid (Without (tag r)) → ¬ (f I.≃ g) → Independent (tag r)
    separate r valid apart =
      witness r refl (λ proof → apart (I.sound (Without (tag r)) valid proof))

  -- In the intended semantics the omitted equation still holds. This
  -- proves loss of completeness, even if completeness of R is unknown.
  module Intended (M : Model) (image : ∀ {m n} → G m n → Model.Hom M m n)
                  (valid : Interpret.Valid M G image R) where
    module I = Interpret M G image

    Complete : Rule → Set
    Complete S = ∀ {m n} {f g : Circuit m n} → f I.≃ g → Theory._≈_ S f g

    necessary : ∀ {l} → Independent l → ¬ (Complete (Without l))
    necessary (witness r refl impossible) complete = impossible (complete (valid r))

    -- Minimal under deletion of a label, with no cardinality assertion.
    MinimalComplete : Set
    MinimalComplete = Complete R × (∀ l → ¬ (Complete (Without l)))

    minimal : Complete R → (∀ l → Independent l) → MinimalComplete
    minimal complete independent = complete , λ l → necessary (independent l)

-- Both ancilla axioms are independent. Count the occurrences of CX when
-- deleting its cancellation law, and of init when deleting init-test.
module Ancilla where
  open A.D

  data Label : Set where
    cancel clean : Label

  tag : ∀ {m n} {f g : Circuit m n} → A.R f g → Label
  tag A.cancel-CX = cancel
  tag A.init-test = clean

  open Labels A.R Label tag

  count : Label → ∀ {m n} → A.Gate m n → ℕ
  count cancel A.cx = 1
  count clean A.init = 1
  count _ _ = 0

  module Counter (l : Label) = Separator (weights +-0-commutativeMonoid) (count l)

  valid : ∀ l → Counter.I.Valid l (Without l)
  valid cancel (keep A.cancel-CX neq) = ⊥-elim (neq refl)
  valid cancel (keep A.init-test _) = refl
  valid clean (keep A.cancel-CX _) = refl
  valid clean (keep A.init-test neq) = ⊥-elim (neq refl)

  independent : ∀ l → Independent l
  independent cancel = Counter.separate cancel A.cancel-CX (valid cancel) λ ()
  independent clean = Counter.separate clean A.init-test (valid clean) λ ()

  module Boolean = Intended P.B.model (λ g → A.run (box g)) P.valid

  necessary : ∀ l → ¬ (Boolean.Complete (Without l))
  necessary l = Boolean.necessary (independent l)
