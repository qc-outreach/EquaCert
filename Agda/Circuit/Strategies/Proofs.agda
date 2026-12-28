{-# OPTIONS --safe --cubical-compatible #-}

-- Proof principles independent of the chosen syntax of normal forms.
module Circuit.Strategies.Proofs where

open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_)
import Circuit.Typed.Diagram as D
open import Circuit.Parameterised.Substitution using (Signature ; Sub ; apply ; module Translate)
import Circuit.Semantics.Model as M

private variable
  m n : ℕ

module Theory {G : Signature} (R : D.Rule G) (meaning : D.Rule G) where
  open D G using (Circuit)
  open D.Theory G R

  Sound Complete : Set
  Sound = ∀ {m n} {f g : Circuit m n} → f ≈ g → meaning f g
  Complete = ∀ {m n} {f g : Circuit m n} → meaning f g → f ≈ g

  -- Reduction and identification of representatives are separate tasks.
  -- Representatives need only be derivably equal. No choice or equality
  -- decision for their semantic domain is required.
  module Normalise {N : ℕ → ℕ → Set}
                   (nf : ∀ {m n} → Circuit m n → N m n)
                   (quoteNF : ∀ {m n} → N m n → Circuit m n)
                   (reduce : ∀ {m n} (f : Circuit m n) → f ≈ quoteNF (nf f)) where
    Join : Set
    Join = ∀ {m n} {f g : Circuit m n} → meaning f g →
             quoteNF (nf f) ≈ quoteNF (nf g)

    complete : Join → Complete
    complete join {f = f} {g} eq =
      trans (reduce f) (trans (join eq) (sym (reduce g)))

    unique : (∀ {m n} {f g : Circuit m n} → meaning f g → nf f ≡ nf g)
           → Complete
    unique equal = complete λ eq → same (equal eq)
      where
        same : ∀ {m n} {x y : N m n} → x ≡ y → quoteNF x ≈ quoteNF y
        same Relation.Binary.PropositionalEquality.refl = refl

  -- A section up to derivation is enough. Expressibility alone supplies
  -- neither the reflection of proofs nor the round trip.
  module Via {H : Signature} (S sem : D.Rule H)
             (encode : Sub G H) (decode : Sub H G) where
    module Back = Translate S R decode
    open D.Theory H S using () renaming (_≈_ to _≈′_)

    -- It suffices to check the round trip on the primitive gates.
    section : (∀ {m n} (g : G m n) → D.box g ≈ apply decode (encode g))
            → (f : Circuit m n) → f ≈ apply decode (apply encode f)
    section ok D.id = refl
    section ok (D.box g) = ok g
    section ok (f D.▷ g) = seq (section ok f) (section ok g)
    section ok (f D.⊗ g) = par (section ok f) (section ok g)

    complete : (∀ {m n} {u v : D.Circuit H m n} → sem u v → u ≈′ v)
             → (∀ {m n} {f g : Circuit m n} → meaning f g →
                 sem (apply encode f) (apply encode g))
             → Back.Valid
             → (∀ {m n} (f : Circuit m n) → f ≈ apply decode (apply encode f))
             → Complete
    complete proved preserve back roundtrip {f = f} {g} eq =
      trans (roundtrip f)
        (trans (Back.derive back (proved (preserve eq))) (sym (roundtrip g)))

-- Present the arrows of any model by a box for each arrow, with local
-- evaluation rules. This gives a reference presentation for translations.
-- It need not be finite or decidable.
module Boxes (A : M.Model) where
  open M.Model A using (Hom ; unit ; _∙_ ; _⊕_) renaming (_≈_ to _∼_)
  open D Hom hiding (module Theory)
  module I = M.Interpret A Hom (λ x → x)

  data Laws : Rule where
    neutral : Laws (id {n}) (box unit)
    serial : (f : Hom m n) → ∀ {p} (g : Hom n p) →
             Laws (box f ▷ box g) (box (f ∙ g))
    parallel : (f : Hom m n) → ∀ {p q} (g : Hom p q) →
               Laws (box f ⊗ box g) (box (f ⊕ g))
    equal : ∀ {f g : Hom m n} → f ∼ g → Laws (box f) (box g)

  module P = Theory Laws I._≃_
  open D.Theory Hom Laws

  valid : I.Valid Laws
  valid neutral = M.Model.refl A
  valid (serial f g) = M.Model.refl A
  valid (parallel f g) = M.Model.refl A
  valid (equal eq) = eq

  sound : P.Sound
  sound = I.sound Laws valid

  normalise : (f : Circuit m n) → f ≈ box (I.eval f)
  normalise id = axiom neutral
  normalise (box x) = refl
  normalise (f ▷ g) = trans (seq (normalise f) (normalise g))
                             (axiom (serial (I.eval f) (I.eval g)))
  normalise (f ⊗ g) = trans (par (normalise f) (normalise g))
                             (axiom (parallel (I.eval f) (I.eval g)))

  module NF = P.Normalise I.eval box normalise

  complete : P.Complete
  complete = NF.complete (λ eq → axiom (equal eq))
