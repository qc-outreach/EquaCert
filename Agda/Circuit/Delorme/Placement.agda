{-# OPTIONS --safe --cubical-compatible #-}

-- Delorme, Definition 3.9 (p. 65). Keep the new control immediately
-- above the target. "Front" means first in the tensor order.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Placement (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc ; _+_)
open import Data.Nat.Properties using (+-comm)
import Relation.Binary.PropositionalEquality as Eq
open import Circuit.Delorme.Language A neg half π
import Circuit.Delorme.Circuit A neg half π S as Code
import Circuit.Delorme.Reference A neg half π S as Ref
open import Circuit.Delorme.Target A neg half π S using (last ; cz)
import Circuit.Typed.Words
open Code using (module C ; module Q ; End ; short ; pad)
open C using (_▷_ ; _⊗_ ; id ; box)

private
  H : End 1
  H = box Q.H

  bottom : ∀ n → End 2 → End (suc (suc n))
  bottom 0 f = f
  bottom (suc n) f = id {1} ⊗ bottom n f

-- Expand the upward CX in the ordinary downward-CX gate alphabet.
Hguard reverse-CX : ∀ n → End (suc (suc n))
Hguard n = bottom n (H ⊗ id {1})
reverse-CX n = bottom n (H ⊗ H ▷ box Q.CX ▷ H ⊗ H)

Routing : Set
Routing = ∀ n → End (suc (suc n))

-- One possible implementation moves the guard across n adjacent controls
-- without ever moving the target. The adaptor allows other implementations.
private
  swap : End 2
  swap = box Q.CX ▷ reverse-CX 0 ▷ box Q.CX

front back : Routing
front 0 = id
front (suc n) = id {1} ⊗ front n ▷ swap ⊗ id {suc n}
back 0 = id
back (suc n) = swap ⊗ id {suc n} ▷ id {1} ⊗ back n

module Layout (F B : Routing) where
  module Successor (n : ℕ) (lower : W → End (suc n)) where
    module Raw = Ref.Successor n lower

    placed : W → End (suc (suc n))
    placed w = F n ▷ Raw.up w ▷ B n

    -- One H pair surrounds both upward CX gates, exactly as drawn.
    rotation : Angle → End (suc (suc n))
    rotation a = placed (R (half a)) ▷ Hguard n ▷ reverse-CX n ▷
                 placed (R (neg (half a))) ▷ reverse-CX n ▷ Hguard n

    gate : Gate → End (suc (suc n))
    gate (phase a) = Raw.control-phase a
    gate (rx a) = rotation a
    gate (x a) = Raw.control-phase (half a) ▷ rotation a
    gate (z a) = Raw.control-phase (half a) ▷ last (suc n) ▷ rotation a ▷ last (suc n)

    module Words = Circuit.Typed.Words.Interpret Q.Gate gate

  ordered : ∀ n → W → End (suc n)
  ordered 0 = short
  ordered (suc n) = Successor.Words.read n (ordered n)

  module In (Laws : C.Rule) where
    open C.Theory Laws

    -- Structural circuit lemmas to be supplied by the target theory.
    -- The symmetry lemma concerns a single reference rotation, and
    -- makes no mention of ordered words or their matrix interpretations.
    record Obligations : Set where
      field
        fb : ∀ n → F n ▷ B n ≈ id
        bf : ∀ n → B n ▷ F n ≈ id
        hh : H ▷ H ≈ id
        move-H : ∀ n → Hguard n ≈ F n ▷ H ⊗ id {suc n} ▷ B n
        orient : ∀ n → Hguard n ▷ reverse-CX n ▷ Hguard n ≈ F n ▷ cz n ▷ B n
        symmetry : ∀ n a → F n ▷ Ref.controlled (suc n) (R a)
                          ≈ Ref.controlled (suc n) (R a) ▷ F n

    private
      pad-cong : ∀ {i j} (e : i + 1 Eq.≡ j) {f g : End i} → f ≈ g →
        Eq.subst End e (f ⊗ id {1}) ≈ Eq.subst End e (g ⊗ id {1})
      pad-cong Eq.refl p = par p refl

      module Conjugate {m : ℕ} (f b : End m) (fb : f ▷ b ≈ id) (bf : b ▷ f ≈ id) where
        wrap : End m → End m
        wrap g = f ▷ g ▷ b

        exchange : ∀ {u v} → u ≈ v → wrap u ≈ wrap v
        exchange p = seq refl (seq p refl)

        fixed : ∀ {g} → f ▷ g ≈ g ▷ f → wrap g ≈ g
        fixed p = trans (sym assoc) (trans (seq p refl)
                    (trans assoc (trans (seq refl fb) right-unit)))

        product : ∀ {g h} → wrap g ▷ wrap h ≈ wrap (g ▷ h)
        product = trans assoc (seq refl (trans assoc
          (trans (seq refl (trans (sym assoc) (trans (seq bf refl) left-unit))) (sym assoc))))

        pair : ∀ {a c u v} → wrap a ≈ u → wrap c ≈ v → wrap (a ▷ c) ≈ u ▷ v
        pair p q = trans (sym product) (seq p q)

      module At (n : ℕ)
                (fb : F n ▷ B n ≈ id) (bf : B n ▷ F n ≈ id)
                (hh : H ▷ H ≈ id)
                (move-H : Hguard n ≈ F n ▷ H ⊗ id {suc n} ▷ B n)
                (orient : Hguard n ▷ reverse-CX n ▷ Hguard n ≈ F n ▷ cz n ▷ B n)
                (symmetry : ∀ a → F n ▷ Ref.controlled (suc n) (R a)
                          ≈ Ref.controlled (suc n) (R a) ▷ F n)
                (ih : ∀ w → ordered n w ≈ Ref.controlled n w) where
        module P₀ = Conjugate (F n) (B n) (fb) (bf)
        module Raw = Ref.Successor n (Ref.controlled n)
        module New = Successor n (ordered n)

        square : Hguard n ▷ Hguard n ≈ id
        square = trans (seq (move-H) (move-H)) (trans P₀.product
          (trans (P₀.exchange (trans (sym interchange) (trans (par hh left-unit) tensor-id)))
                 (trans (seq refl left-unit) (fb))))

        module Guard = Conjugate (Hguard n) (Hguard n) square square

        -- In front order the guard is disjoint from the smaller circuit.
        disjoint : ∀ w → Hguard n ▷ New.placed w ≈ New.placed w ▷ Hguard n
        disjoint w = trans (seq (move-H) refl) (trans P₀.product
          (trans (P₀.exchange (commute H (ordered n w)))
                 (trans (sym P₀.product) (seq refl (sym (move-H))))))

        place : ∀ w → New.placed w ≈ P₀.wrap (Raw.up w)
        place w = P₀.exchange (par refl (ih w))

        rotation : ∀ a → New.rotation a ≈ Raw.rotation a
        rotation a = trans (seq (place (R t))
                       (trans (seq refl (trans (seq refl (sym assoc)) (sym assoc)))
                              (Guard.pair (orient) (Guard.pair middle (orient)))))
          (trans (seq refl (trans (seq refl P₀.product) P₀.product))
                 (trans P₀.product (P₀.fixed (symmetry a))))
          where
          t = half a
          middle : Guard.wrap (New.placed (R (neg t))) ≈ P₀.wrap (Raw.up (R (neg t)))
          middle = trans (Guard.fixed (disjoint (R (neg t)))) (place (R (neg t)))

        phase-ok : ∀ a → New.Raw.control-phase a ≈ Raw.control-phase a
        phase-ok a = pad-cong (+-comm (suc n) 1) (ih (Z a))

        gate-ok : ∀ g → New.gate g ≈ Raw.gate g
        gate-ok (phase a) = phase-ok a
        gate-ok (rx a) = rotation a
        gate-ok (x a) = seq (phase-ok (half a)) (rotation a)
        gate-ok (z a) = seq (phase-ok (half a)) (seq refl (seq (rotation a) refl))

        word-ok : ∀ w → ordered (suc n) w ≈ Ref.controlled (suc n) w
        word-ok ε = refl
        word-ok [ g ]ʷ = gate-ok g
        word-ok (u • v) = seq (word-ok u) (word-ok v)

    -- Expose the width-local step for proofs by simultaneous induction.
    next : ∀ n → F n ▷ B n ≈ id → B n ▷ F n ≈ id → H ▷ H ≈ id →
           Hguard n ≈ F n ▷ H ⊗ id {suc n} ▷ B n →
           Hguard n ▷ reverse-CX n ▷ Hguard n ≈ F n ▷ cz n ▷ B n →
           (∀ a → F n ▷ Ref.controlled (suc n) (R a)
             ≈ Ref.controlled (suc n) (R a) ▷ F n) →
           (∀ w → ordered n w ≈ Ref.controlled n w) →
           ∀ w → ordered (suc n) w ≈ Ref.controlled (suc n) w
    next = At.word-ok

    bridge : Obligations → ∀ n w → ordered n w ≈ Ref.controlled n w
    bridge laws 0 w = refl
    bridge laws (suc n) = next n (fb n) (bf n) hh (move-H n)
      (orient n) (symmetry n) (bridge laws n)
      where open Obligations laws
