{-# OPTIONS --safe --cubical-compatible #-}

-- The zero-control and one-control cases of Theorem 3.33 use no
-- assumptions about derivability in QC. All inputs are scalar or
-- angle facts. The same derivation below is used to initialise the
-- general induction and the proof of the three-wire identity.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.First (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π
open import Circuit.Delorme.Thesis A neg half π S
open import Circuit.Delorme.Placement A neg half π S using (front ; back ; Hguard ; reverse-CX)
open import Circuit.Delorme.Target A neg half π S renaming (cz to CZ) using (last)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; End ; compile)
open C using (id ; box ; _▷_ ; _⊗_)
import Circuit.Delorme.Angles as Angles
import Circuit.Delorme.Sign as Sign
import Circuit.Delorme.Two as Two
import Circuit.Delorme.Distance as Distance
import Circuit.Delorme.Coefficients as Coeff
import Circuit.Delorme.Stage as Stage

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (coeff : Q.Coefficients)
            (data₀ : Coeff.For.Data A neg half π S coeff Euler)
            (half-neg : ∀ a → half (neg a) ≈θ neg (half a))
            (ar : Angles.With.Arithmetic A neg half π S Euler) where
  open Theory Euler using (module T)
  open T using (_≈_ ; refl ; seq ; trans ; sym ; left-unit ; right-unit)
  module J = Q.Semantics.I coeff
  module W₀ = Stage.With A neg half π S Euler
  module L = W₀.L
  module P₀ = W₀.Proof coeff data₀ half-neg
  module K = P₀.K
  module TwoWire = Two.With A neg half π S Euler
  module S₀ = Sign.With A neg half π S Euler

  zero : W₀.Certified 0
  zero = W₀.Start.zero (K.Data.period data₀) ar

  private
    orient₀ : Hguard 0 ▷ reverse-CX 0 ▷ Hguard 0 ≈ front 0 ▷ CZ 0 ▷ back 0
    orient₀ = trans (Distance.With.local-cz A neg half π S Euler)
                    (sym (trans left-unit right-unit))
    module Next = P₀.Next 0 zero L.cx² L.scalar₀ orient₀ (λ _ → trans left-unit (sym right-unit))

  one : W₀.Certified 1
  one = Next.advance record
    { cx² = L.cx² ; gu = L.plain₀ ; gv = L.parity₀ ; vp = L.scalar₀
    ; vx = TwoWire.axis ; zz = TwoWire.commuteZ
    ; signπ = S₀.Proof.sign₀ coeff data₀ ar } S₀.echo₀

  no-control : ∀ u v → λⁿ 0 u J.≃ λⁿ 0 v → λⁿ 0 u ≈ λⁿ 0 v
  no-control = P₀.complete zero

  one-control : ∀ u v → λⁿ 1 u J.≃ λⁿ 1 v → λⁿ 1 u ≈ λⁿ 1 v
  one-control = P₀.complete one
