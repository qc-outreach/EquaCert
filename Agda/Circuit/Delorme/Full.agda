{-# OPTIONS --safe --cubical-compatible #-}

-- Close all twelve local obligations and both routing obligations at
-- once. The induction parameter counts controls, including zero.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Full (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc)
open import Data.Product.Base using (_×_)
open import Circuit.Delorme.Language A neg half π
open import Circuit.Delorme.Step A neg half π using (G ; U ; V)
open import Circuit.Delorme.Thesis A neg half π S using (module Theory ; λⁿ ; τ)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module Q)
import Circuit.Delorme.Coefficients as Coeff
import Circuit.Delorme.Angles as Angles
import Circuit.Delorme.First as First
import Circuit.Delorme.Link as Link
import Circuit.Delorme.Axis as Axis
import Circuit.Delorme.Guard as Guard
import Circuit.Delorme.Scalar as Scalar
import Circuit.Delorme.ZSym as ZSym
import Circuit.Delorme.RSym as RSym
import Circuit.Delorme.Overlap as Overlap
import Circuit.Delorme.Commute as Commute
import Circuit.Delorme.Restrict as Restrict
import Circuit.Delorme.Echo as Echo
import Circuit.Delorme.Derivation as Derivation

module With (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (coeff : Q.Coefficients)
            (data₀ : Coeff.For.Data A neg half π S coeff Euler)
            (half-neg : ∀ a → half (neg a) ≈θ neg (half a))
            (ar : Angles.With.Arithmetic A neg half π S Euler)
            (full : half τ ≈θ π) where
  open Theory Euler using (module T ; ax ; zₙ ; PlacementLemmas)
  open T using (_≈_ ; axiom ; trans ; sym ; left-unit ; right-unit)
  open First.With A neg half π S Euler coeff data₀ half-neg ar using
    (zero ; module W₀ ; module L ; module K ; module P₀ ; module TwoWire ; module S₀ ; module J)
  open W₀ using (Certified ; module D)
  open Link.With A neg half π S Euler coeff data₀ half-neg ar full using (link ; from-z₂)
  open Derivation.At A neg half π S using (read)
  open Guard.With A neg half π S Euler link using (module Route ; parity-pass)
  open Scalar.With A neg half π S Euler link using (scalar)
  open Axis.With A neg half π S Euler from-z₂ using (axis)
  open Echo.With A neg half π S Euler link coeff data₀ using (echo)
  open ZSym.With A neg half π S Euler link using (Symmetry ; Rotation) renaming (step to cycle)
  open RSym.With A neg half π S Euler link coeff data₀ half-neg using () renaming (step to rotate)
  open Restrict.With A neg half π S Euler link coeff data₀ using (Restricted)
    renaming (step to restrict ; zero to initial)
  open Commute.With A neg half π S Euler link using (Plain ; Parity ; cx-square)
    renaming (step to commute)
  open Overlap.With A neg half π S Euler link using (Paired ; plain)
    renaming (step to paired-step ; zero to empty)
  open P₀.Build using (comm ; inputs)

  record State (n : ℕ) : Set where
    field
      cert : Certified n
      cyclic : Symmetry n
      rotation : Rotation n
      paired : Paired n
      parity : Parity n
      restricted : Restricted n

    pass : Plain n
    pass = plain (K.I.Inputs.projections inputs) n cert paired (λ a → sym (cyclic a))

  start : State 0
  start = record
    { cert = zero ; cyclic = λ _ → trans left-unit (sym right-unit)
    ; rotation = λ _ → trans left-unit (sym right-unit)
    ; paired = empty ; parity = TwoWire.commuteZ ; restricted = initial zero }

  -- For one control the sign law follows from (cz). With two or more
  -- controls, first put the full turn into the diagonal expansion.
  sign : ∀ n → State n → read n (G π • V (Z π)) ≈ read n (U (Z π))
  sign 0 _ = S₀.Proof.sign₀ coeff data₀ ar
  sign (suc k) s = Next.sign full (axiom (ax (zₙ k))) pass
    where
    open State s
    n = suc k
    module Next = P₀.Next n cert (cx-square n) (scalar n) (Route.orient n) rotation

  module At (n : ℕ) (s : State n) where
    open State s
    module Next = P₀.Next n cert (cx-square n) (scalar n) (Route.orient n) rotation

    slice : D.Slice n
    slice = record
      { cx² = cx-square n ; gu = pass
      ; gv = λ a b → parity-pass n a b (pass a b)
      ; vp = scalar n ; vx = axis n (Certified.basis cert)
      ; zz = parity ; signπ = sign n s }

    replace : Next.Change.EchoLaw
    replace = echo n cert slice restricted

    next : Certified (suc n)
    next = Next.advance slice replace

    advance : State (suc n)
    advance = record
      { cert = next
      ; cyclic = cycle n cert next cyclic pass rotation
      ; rotation = rotate n cert pass parity rotation
      ; paired = paired-step comm n cert pass parity paired
      ; parity = commute comm n cert pass parity
      ; restricted = restrict zero n cert slice restricted }

  proof : ∀ n → State n
  proof 0 = start
  proof (suc n) = At.advance n (proof n)

  -- Retain the old interfaces so users can reuse any individual law.
  module Phase = Angles.With.Proof A neg half π S Euler (K.Data.period data₀) ar
  local : L.Requirements
  local = record
    { p-label = Phase.p-label ; z-label = Phase.z-label ; z-add = Phase.z-add
    ; distant = Route.distant
    ; plain-pass = λ n → State.pass (proof (suc n))
    ; parity-pass = λ n → D.Slice.gv (At.slice (suc n) (proof (suc n)))
    ; scalar = λ n → scalar (suc n)
    ; axis = λ n → axis n (Certified.basis (State.cert (proof n)))
    ; commuteZ = λ n → State.parity (proof n)
    ; sign = λ n → sign n (proof n)
    ; swap = λ n → Certified.basis (State.cert (proof (suc n)))
    ; echo = λ n → At.replace n (proof n) }

  routing : PlacementLemmas
  routing = record
    { orient = Route.orient ; symmetry = λ n → State.rotation (proof n) }

  complete : ∀ n u v → λⁿ n u J.≃ λⁿ n v → λⁿ n u ≈ λⁿ n v
  complete = L.RelativeQC.theorem3-33 coeff data₀ half-neg local routing
