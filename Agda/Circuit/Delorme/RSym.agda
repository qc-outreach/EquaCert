{-# OPTIONS --safe --cubical-compatible #-}

-- The rotation is unchanged when we cycle the control wires. For the
-- first two controls work in the Hadamard basis, where swapping them
-- interchanges exactly two commuting parity phases.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.RSym (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc)
open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π using (Angle ; Z ; R ; _≈θ_)
open import Circuit.Delorme.Thesis A neg half π S using (module Theory ; σ ; cross)
open import Circuit.Delorme.Placement A neg half π S using (front)
open import Circuit.Delorme.Reference A neg half π S using (controlled)
open import Circuit.Delorme.Target A neg half π S using (last ; cz)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; End ; compile ; cx)
open C using (id ; _⊗_ ; _▷_)
import Circuit.Delorme.Distance as Dist
import Circuit.Delorme.Guard as Guard
import Circuit.Delorme.Scalar as Scalar
import Circuit.Delorme.Coefficients as Coeff
import Circuit.Delorme.Stage as Stage
import Circuit.Delorme.Commute as Comm
import Circuit.Delorme.ZSym as ZSym

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (link : Dist.With.Bridge A neg half π S Euler)
            (coeff : Q.Coefficients)
            (data₀ : Coeff.For.Data A neg half π S coeff Euler)
            (half-neg : ∀ a → half (neg a) ≈θ neg (half a)) where
  open Theory Euler using (module T ; module Prior)
  open T using (_≈_ ; refl ; seq ; par ; trans ; sym ; assoc ; left-unit ; right-unit)
  open Stage.With A neg half π S Euler using (Certified ; module L ; module B)
  open Guard.With A neg half π S Euler link using
    (up ; push ; push₃ ; top ; product ; lift ; change ; _∥_ ; module Route)
  open Scalar.With A neg half π S Euler link using (scalar ; middle)
  open ZSym.With A neg half π S Euler link using (Rotation ; front-pad ; front-last)
  open Comm.With A neg half π S Euler link using
    (module At ; Plain ; Parity ; module Conj ; left ; cx-square)
  open Dist.With A neg half π S Euler using (disjoint)
  open Coeff.For.Build A neg half π S coeff Euler data₀ using (comm)

  module Case (n : ℕ) (cert : Certified n) (plain : Plain n) (zz : Parity n) where
    open Certified cert
    open At n using (module F ; module N ; module Swap ; A' ; B' ; exchange ; module Proof)
    open Proof comm cert plain zz using (u ; v ; fu-v)
    module H = Conj (last (suc (suc n))) (L.hh-all (suc (suc n)))
    module Lower = Prior.Width.At coeff data₀ half-neg n derive
      (L.hh-all (suc n)) (cx-square n) (L.fix-all n) (scalar n) basis

    rotate : Angle → End (suc (suc (suc n)))
    rotate a = controlled (suc (suc n)) (R a)

    lower : ∀ a → H.wrap (up (controlled (suc n) (R a))) ≈
                   u (half a) ▷ v (neg (half a))
    lower a = trans push₃ (trans (par refl
      (trans (Lower.H.exchange (Lower.Replace.rotation-ok reference a)) (Lower.z-form a)))
      (trans (sym push) (seq refl (sym push₃))))

    phases : Angle → Angle → Angle → End (suc (suc (suc n)))
    phases p q r = u p ▷ v q ▷ F.wrap (u q) ▷ F.wrap (v r)

    expand : ∀ a → H.wrap (rotate a) ≈
             phases (half (half a)) (neg (half (half a))) (neg (half (neg (half a))))
    expand a = trans (H.pair (lower t)
      (H.pair (H.twice A') (H.pair (lower (neg t)) (H.twice A'))))
      (trans (seq refl (F.pair (F.exchange rename) refl)) assoc)
      where
      t = half a
      rename : u (half (neg t)) ≈ u (neg (half t))
      rename = par refl (par refl (derive (B.axiom (B.zθ (half-neg t)))))

    forward : Swap.wrap A' ≈ B'
    forward = trans (Swap.exchange (Route.by-control n)) (Swap.twice B')

    backward : Swap.wrap B' ≈ A'
    backward = sym (Route.by-control n)

    stable : ∀ a → Swap.wrap (u a) ≈ u a
    stable a = Swap.fixed (disjoint σ _)

    first : ∀ a → Swap.wrap (v a) ≈ F.wrap (u a)
    first a = Swap.pair backward (Swap.pair (stable a) backward)

    second : ∀ a → Swap.wrap (F.wrap (u a)) ≈ v a
    second a = Swap.pair forward (Swap.pair (stable a) forward)

    both : ∀ a → Swap.wrap (F.wrap (v a)) ≈ F.wrap (v a)
    both a = trans (Swap.pair forward (Swap.pair (first a) forward)) (sym (exchange (u a)))

    preserve : ∀ p q r → Swap.wrap (phases p q r) ≈ phases p q r
    preserve p q r = trans (Swap.pair (stable p)
       (Swap.pair (first q) (Swap.pair (second q) (both r))))
       (seq refl (trans (sym assoc) (trans (seq (fu-v q q) refl) assoc)))

    swap : ∀ a → top n ∥ rotate a
    swap a = H.reflect (change (H.fixed (sym (disjoint σ (last n)))) (expand a)
               (commutes _ _ _))
      where
      commutes : ∀ p q r → top n ∥ phases p q r
      commutes p q r = trans (sym right-unit) (trans (seq refl (sym (Theory.swap² Euler n)))
        (trans assoc (trans (seq refl (sym assoc))
          (trans (sym assoc) (seq (preserve p q r) refl)))))

    -- The smaller permutation only touches the intermediate bank.
    bypass : up (front n) ∥ cz (suc n)
    bypass = product edge (product wire edge)
      where
      edge = lift (front-last n)
      wire : up (front n) ∥ cx (suc n)
      wire = change (par refl (front-pad n)) refl (sym (middle n (cross n)))

    step : Rotation n → Rotation (suc n)
    step ih a = left (product (lift (ih (half a)))
      (product bypass (product (lift (ih (neg (half a)))) bypass))) (swap a)

  step : ∀ n → Certified n → Plain n → Parity n → Rotation n → Rotation (suc n)
  step = Case.step
