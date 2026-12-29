{-# OPTIONS --safe --cubical-compatible #-}

-- Derive CX reversal and the three-CX swap implementation in the
-- alphabet with primitive wire symmetry.  No equation for an encoded
-- swap is used to establish a property of the primitive one.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.OriginalSwap (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π using (Angle)
open import Circuit.Delorme.Original A neg half π S using
  (module O ; module Theory ; End ; swap ; CX ; rev ; H ; phase ; natural ; cross ; right ; involution)
open O using (id ; _⊗_ ; _▷_)

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (square : Theory.T._≈_ Euler (CX ▷ CX) id) where
  open Theory Euler using (module T ; ax ; wire ; bg ; hh ; cz ; cx-phase)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ;
                left-unit ; right-unit ; interchange ; tensor-id)

  private
    module Conj (f : End 2) (ff : f ▷ f ≈ id) where
      wrap : End 2 → End 2
      wrap g = f ▷ g ▷ f

      exchange : ∀ {g h} → g ≈ h → wrap g ≈ wrap h
      exchange e = T.context e f f

      remove : ∀ (g : End 2) → f ▷ f ▷ g ≈ g
      remove g = trans (sym assoc) (trans (seq ff refl) left-unit)

      twice : ∀ g → wrap (wrap g) ≈ g
      twice g = trans (seq refl assoc) (trans (remove _)
                  (trans assoc (trans (seq refl ff) right-unit)))

      pair : ∀ {a b u v} → wrap a ≈ u → wrap b ≈ v → wrap (a ▷ b) ≈ u ▷ v
      pair p q = trans (sym (trans assoc (seq refl (trans assoc
        (trans (seq refl (remove _)) (sym assoc)))))) (seq p q)

      triple : ∀ {a b c u v w} → wrap a ≈ u → wrap b ≈ v → wrap c ≈ w →
               wrap (a ▷ b ▷ c) ≈ u ▷ v ▷ w
      triple p q r = pair p (pair q r)

    module Swap = Conj swap (axiom (wire involution))
    module Down = Conj CX square

    -- First use only the primitive swap's naturality and involution.
    unit-cross : cross 1 ≈ swap
    unit-cross = trans (seq tensor-id (axiom (wire (right swap)))) left-unit

    slide : ∀ (f : End 1) → f ⊗ id {1} ▷ swap ≈ swap ▷ id {1} ⊗ f
    slide f = trans (seq refl (sym unit-cross))
      (trans (axiom (wire (natural f))) (seq unit-cross refl))

    swap-left : ∀ (f : End 1) → Swap.wrap (f ⊗ id {1}) ≈ id {1} ⊗ f
    swap-left f = trans (seq refl (slide f)) (Swap.remove _)

    swap-right : ∀ (f : End 1) → Swap.wrap (id {1} ⊗ f) ≈ f ⊗ id {1}
    swap-right f = trans (Swap.exchange (sym (swap-left f))) (Swap.twice _)

    same : ∀ (f : End 1) → Swap.wrap (f ⊗ f) ≈ f ⊗ f
    same f = trans (Swap.exchange (trans (par (sym right-unit) (sym left-unit)) interchange))
      (trans (Swap.pair (swap-left f) (swap-right f))
             (trans (sym interchange) (par left-unit right-unit)))

    -- (bg) makes CX followed by the reverse CX equal to swap then CX.
    -- Cancelling the latter CX yields a swap with an actual reverse CX.
    three : Down.wrap rev ≈ swap
    three = trans (sym assoc) (trans (seq (axiom (ax bg)) refl)
      (trans assoc (trans (seq refl square) right-unit)))

    -- Reflect the control-phase axiom, then conjugate by CX. By (bg)
    -- this says that a phase applied to the parity is swap-invariant.
    reverse-phase : ∀ t → rev ▷ id {1} ⊗ phase t ▷ rev ≈ id {1} ⊗ phase t
    reverse-phase t = trans (sym (Swap.triple refl (swap-left (phase t)) refl))
      (trans (Swap.exchange (axiom (ax (cx-phase t)))) (swap-left (phase t)))

    parity : ∀ t → Swap.wrap (Down.wrap (id {1} ⊗ phase t)) ≈ Down.wrap (id {1} ⊗ phase t)
    parity t = trans (sym (Down.triple three refl three)) (Down.exchange (reverse-phase t))

    first second : End 2
    first = H ⊗ id {1}
    second = id {1} ⊗ H

    module First = Conj first (trans (sym interchange)
      (trans (par (axiom (ax hh)) left-unit) tensor-id))

    -- The right side of (cz) consists entirely of two equal phases
    -- followed by a parity phase. Thus its two orientations coincide.
    orient : second ▷ CX ▷ second ≈ First.wrap rev
    orient = trans (axiom (ax cz))
      (trans (sym (Swap.pair (same (phase (half π))) (parity (neg (half π)))))
        (trans (Swap.exchange (sym (axiom (ax cz))))
               (Swap.triple (swap-right H) refl (swap-right H))))

    basis : First.wrap (second ▷ CX ▷ second) ≈ H ⊗ H ▷ CX ▷ H ⊗ H
    basis = trans (seq refl assoc) (trans (seq refl (seq refl assoc)) (trans (sym assoc)
      (seq (trans (sym interchange) (par right-unit left-unit))
        (seq refl (trans (sym interchange) (par left-unit right-unit))))))

  reverse-ok : H ⊗ H ▷ CX ▷ H ⊗ H ≈ rev
  reverse-ok = trans (sym basis) (trans (First.exchange orient) (First.twice rev))

  swap-ok : CX ▷ (H ⊗ H ▷ CX ▷ H ⊗ H) ▷ CX ≈ swap
  swap-ok = trans (Down.exchange reverse-ok) three
