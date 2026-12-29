{-# OPTIONS --safe --cubical-compatible #-}

-- The two-wire sign rule follows from (cz) by squaring. All signs are
-- retained, since a phase on the control changes a relative phase.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Sign (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product.Base using (_×_)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; End ; compile ; short)
open C using (id ; _▷_ ; _⊗_)
open import Circuit.Delorme.Thesis A neg half π S using (module Theory ; π/2 ; τ)
import Circuit.Delorme.Target A neg half π S as Target
import Circuit.Delorme.Coefficients A neg half π S as Coeff
import Circuit.Delorme.Angles A neg half π S as Angles
import Circuit.Delorme.Local A neg half π S as Local
import Circuit.Delorme.Two A neg half π S as Two
open import Circuit.Delorme.Step A neg half π using (U ; V ; G)
import Circuit.Delorme.Derivation A neg half π S as Derivation

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  open Theory Euler
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; axiom ; assoc ; left-unit ; right-unit)
  open Derivation.At using (read)
  module L = Local.With Euler
  module D = Two.With Euler
  module Basis = D.Conjugate (Target.last 1) (L.hh-all 1)

  -- The two parallel phase gates of (cz) are written sequentially in
  -- the compiler. Splitting them is just interchange and units.
  cz₀ : Target.cz 0 ≈ compile 1 (Z π)
  cz₀ = trans (axiom (ax cz))
    (trans (seq (trans (sym (par right-unit left-unit)) T.interchange) refl) assoc)

  echo₀ : ∀ t →
    Target.cz 0 ▷ id {1} ⊗ compile 0 (X t) ▷ Target.cz 0 ≈
    compile 1 (Z π) ▷ id {1} ⊗ compile 0 (X t) ▷ compile 1 (Z π)
  echo₀ t = seq cz₀ (seq refl cz₀)

  cz² : Target.cz 0 ▷ Target.cz 0 ≈ id
  cz² = trans (sym (Basis.pair refl refl)) (trans (Basis.exchange L.cx²) Basis.unit)

  private
    -- Group two commuting factors in a square.
    square : ∀ {f g : End 2} → f ▷ g ≈ g ▷ f →
             (f ▷ g) ▷ (f ▷ g) ≈ (f ▷ f) ▷ (g ▷ g)
    square fg = trans assoc (trans (seq refl
      (trans (sym assoc) (trans (seq (sym fg) refl) assoc))) (sym assoc))

    -- In a monoid, a left and a right inverse of the same element agree.
    inverses : ∀ {f g k : End 2} → f ▷ g ≈ id → g ▷ k ≈ id → f ≈ k
    inverses fg gk = trans (sym right-unit) (trans (seq refl (sym gk))
      (trans (sym assoc) (trans (seq fg refl) left-unit)))

    first second parity : Angle → End 2
    first a = read 0 (G a)
    second a = read 0 (U (Z a))
    parity a = read 0 (V (Z a))

    -- Write CZ as a negative parity phase times the two positive
    -- single-wire phases. This order needs only a right angle inverse.
    singles = first π/2 ▷ second π/2
    minus = parity (neg π/2)
    plus = parity π/2

    diagonal : minus ▷ singles ≈ singles ▷ minus
    diagonal = trans (sym assoc) (trans (seq (L.parity₀ π/2 (Z (neg π/2))) refl)
      (trans assoc (trans (seq refl (D.commuteZ (neg π/2) π/2)) (sym assoc))))

    negative-first : Target.cz 0 ≈ minus ▷ singles
    negative-first = trans cz₀ (trans (sym assoc) (sym diagonal))

    cancel : (minus ▷ minus) ▷ (singles ▷ singles) ≈ id
    cancel = trans (sym (square diagonal))
      (trans (seq (sym negative-first) (sym negative-first)) cz²)

  module Proof (coeff : Q.Coefficients)
               (data₀ : Coeff.For.Data coeff Euler)
               (arith : Angles.With.Arithmetic Euler) where
    open Coeff.For.Data data₀ using (period ; double ; inverse)
    open Angles.With.Proof Euler period arith using (z-add ; z-label)

    private
      fuse : ∀ a b {c} → (a +θ b) ≈θ c → short (Z a) ▷ short (Z b) ≈ short (Z c)
      fuse a b eq = trans (z-add a b) (z-label eq)

      twice-single : short (Z π/2) ▷ short (Z π/2) ≈ short (Z π)
      twice-single = fuse π/2 π/2 (double π)

      twice-both : singles ▷ singles ≈ first π ▷ second π
      twice-both = trans (square (sym (L.plain₀ π/2 (Z π/2))))
        (seq (trans (sym T.interchange) (par twice-single left-unit))
             (trans (sym T.interchange) (par left-unit twice-single)))

      twice-parity : plus ▷ plus ≈ parity π
      twice-parity = trans (sym (D.Down.pair refl refl))
        (D.Down.exchange (trans (sym T.interchange) (par left-unit twice-single)))

      opposite : plus ▷ minus ≈ id
      opposite = trans (sym (D.Down.pair refl refl))
        (trans (D.Down.exchange (trans (sym T.interchange)
           (trans (par left-unit erase) T.tensor-id))) D.Down.unit)
        where
        erase : short (Z π/2) ▷ short (Z (neg π/2)) ≈ id
        erase = trans (fuse π/2 (neg π/2) (inverse π/2))
                      (trans (sym (z-label period)) (axiom (ax z-period)))

      first² : first π ▷ first π ≈ id
      first² = trans (sym T.interchange)
        (trans (par (trans (z-add π π) (axiom (ax z-period))) left-unit) T.tensor-id)

    -- The π phase on the XOR of two bits equals the product of their
    -- individual π phases. Cancel the first to obtain the sign rule.
    split : parity π ≈ first π ▷ second π
    split = trans (sym twice-parity)
      (trans (inverses (nested opposite opposite) cancel) twice-both)

    sign₀ : read 0 (G π • V (Z π)) ≈ read 0 (U (Z π))
    sign₀ = trans (seq refl split)
      (trans (sym assoc) (trans (seq first² refl) left-unit))
