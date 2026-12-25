{-# OPTIONS --safe --cubical-compatible #-}

-- Delorme, Wielding Quantum Circuits, Theorem 3.33. Equality is exact,
-- including the global phase. Every circuit equation in the conclusion
-- follows from Figure 2 and the structural laws of the wire calculus.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Typed.DelormeQC (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Product.Base using (_×_)
open import Typed.Delorme.Language A neg half π using (Angle ; _≈θ_ ; P ; R ; Z ; _+θ_ ; _•_)
open import Typed.Delorme.Original A neg half π S using (module Theory ; τ)
  renaming (ordered to λⁿ)
open import Typed.Delorme.Circuit A neg half π S using (module Q)
import Typed.Delorme.Angles as Angles
import Typed.Delorme.Coefficients as Coeff
import Typed.Delorme.Full as Full
import Typed.Delorme.Examples as Examples
import Typed.Delorme.RoutingMatrix as RoutingMatrix
import Typed.ControlledMatrix S as CM
open import Typed.Matrices S using (_∼_)
import Typed.Delorme.OriginalSemantics as Semantics
import Typed.Delorme.Translate as Translate

-- The remaining parameters are coefficient, Euler and angle facts.
-- No circuit derivations or soundness of the full QC theory are inputs.
module Theorem (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
               (coeff : Q.Coefficients)
               (data₀ : Coeff.For.Data A neg half π S coeff Euler)
               (half-neg : ∀ a → half (neg a) ≈θ neg (half a))
               (ar : Angles.With.Arithmetic A neg half π S Euler)
               (full : half τ ≈θ π) where
  open Theory.T Euler using (_≈_ ; trans ; sym)
  open Semantics.With A neg half π S Euler coeff data₀ half-neg
    using (module M ; module J) renaming (ordered-ok to matrices)
  open Full.With A neg half π S Euler coeff data₀ half-neg ar full using (complete)
  open Translate.With A neg half π S Euler using (ordered-ok ; translate)

  theorem3-33 : ∀ n u v → λⁿ n u J.≃ λⁿ n v → λⁿ n u ≈ λⁿ n v
  theorem3-33 n u v eq = trans (sym (ordered-ok n u))
    (trans (translate (complete n u v
      (M.trans (M.sym (matrices n u)) (M.trans eq (matrices n v)))))
      (ordered-ok n v))

  -- Users can prove just a one-qubit equality and obtain a derivation
  -- inside the specified controls at any width.
  module K = Coeff.For A neg half π S coeff Euler

  semantics : ∀ n w → J.eval (λⁿ n w) ∼ CM.lift n (K.Sem.eval w)
  semantics n w = M.trans (matrices n w)
    (RoutingMatrix.With.ordered A neg half π S coeff Euler data₀ half-neg n w)

  under-controls : ∀ n u v → K.Sem.eval u ∼ K.Sem.eval v → λⁿ n u ≈ λⁿ n v
  under-controls n u v eq = theorem3-33 n u v (M.trans (semantics n u)
    (M.trans (CM.preserve n {K.Sem.eval u} {K.Sem.eval v} eq) (M.sym (semantics n v))))

  -- Regression cases exercise parameters and the observable scalar.
  phase-fusion : ∀ n a b → λⁿ n (Z a • Z b) ≈ λⁿ n (Z (a +θ b))
  phase-fusion n a b = under-controls n (Z a • Z b) (Z (a +θ b))
    (Q.Semantics.checked coeff (Q.fuse a b))

  full-turn : ∀ n → λⁿ n (R τ) ≈ λⁿ n (P π)
  full-turn n = under-controls n (R τ) (P π)
    (Example.T.sound (Example.Rotation.r-phase full 0))
    where
    module Example = Examples.Test A neg half π S coeff Euler data₀
