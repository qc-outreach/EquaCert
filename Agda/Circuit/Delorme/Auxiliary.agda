{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Auxiliary (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product using (Σ ; _×_ ; _,_ ; ∃ ; ∃₂ ; proj₁ ; proj₂)

open import Data.Nat.Base using (ℕ ; suc)
import Circuit.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; compile ; cx ; guardZ ; short)
open import Circuit.Delorme.Step A neg half π
open import Circuit.Delorme.Expand A neg half π using (expand)
import Circuit.Delorme.Bridge A neg half π as Bridge
import Circuit.Delorme.Coefficients A neg half π S as Coeff

-- Delorme, Wielding Quantum Circuits, §3.2.4 (Theorem 3.33).
-- This module handles the auxiliary presentation. Circuit.Delorme.QC
-- derives the result in Figure 2. See docs/DELORME.md for parameters.
import Circuit.Delorme.Derivation A neg half π S as Derivation
import Circuit.Delorme.Compiler A neg half π S as Compiler
import Circuit.Control.BlockControl S as Block
import Circuit.Control.ControlledMatrix S as CM
open import Circuit.Semantics.Matrices S hiding (B)
open import Data.Bool.Base using (true ; false)

import Circuit.Delorme.Reference A neg half π S as Ref
import Circuit.Delorme.Target A neg half π S as Target
open Ref using () renaming (controlled to λⁿ)

module Theorem (coeff : Q.Coefficients)
               (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
               (data₀ : Coeff.For.Data coeff Euler) where
  module K = Coeff.For coeff Euler
  module H = K.Build data₀
  module J = K.Sem.QS.I
  module M = K.Sem.QS.V
  module Basis = Derivation.Basis Euler
  module Check = Compiler.With coeff Euler data₀
  module P₀ = K.I.F
  module L = K.I.L
  module At = Derivation.At
  open Basis using (Rules)
  open C.Theory Rules using (_≈_ ; axiom)
  open J using (_≃_)

  -- Parametric transfer to an ordinary diagram theory. The supplied
  -- proofs concern the listed local equations only, at their own widths.
  module Over (R : C.Rule) (prior : Basis.Target.Admits R) where
    module T = C.Theory R
    module D₀ = Basis.Target.Derive R coeff data₀ prior

    complete-expanded : ∀ n u v → compile n u ≃ compile n v → compile n u T.≈ compile n v
    complete-expanded n u v eq = D₀.induction n (H.base (Check.reflect n u v eq))

  -- In the explicit auxiliary presentation all premises of the
  -- syntactic induction can be discharged immediately.
  complete : ∀ n u v → compile n u ≃ compile n v → compile n u ≈ compile n v
  complete = Over.complete-expanded Rules axiom

  -- A second entry point starts directly from block-matrix equality.
  controlled : ∀ n u v →
    CM.lift n (K.Sem.eval u) ∼ CM.lift n (K.Sem.eval v) → compile n u ≈ compile n v
  controlled n u v p = complete n u v
    (M.trans (Check.correct n u) (M.trans p (M.sym (Check.correct n v))))

  -- Independently check all the auxiliary equations. The two projections
  -- see the exact phase of every active block.
  private
    module AtWidth (n : ℕ) where
      view : ∀ {d e} → d L.≈ e → At.read n d ≃ At.read n e
      view {d} {e} p =
        M.trans (Check.blocks n (Check.correct n) d)
          (M.trans (Block.respect (Check.lift-proof n (project false))
                                  (Check.lift-proof n (project true)))
                   (M.sym (Check.blocks n (Check.correct n) e)))
        where
        project = P₀.map (K.I.Inputs.projections H.inputs) p

    check : J.Valid Rules
    check (Basis.one {u} {v} p) = M.trans (Check.short-ok u)
      (M.trans (K.T.sound (K.Data.conditions data₀) (K.B.axiom p)) (M.sym (Check.short-ok v)))
    check (Basis.twice n) = M.trans (M.seq (Check.L.correct n) (Check.L.correct n))
      (M.trans (Block.compose δ (Check.L.target n) δ (Check.L.target n))
        (M.trans (Block.respect M.left-unit (Check.target² n)) Block.idle))
    check (Basis.plain-pass n a b) = AtWidth.view n (L.axiom (L.gu a b))
    check (Basis.parity-pass n a b) = AtWidth.view n (L.axiom (L.gv a b))
    check (Basis.scalar n a) = AtWidth.view n (L.axiom (L.vp a))
    check (Basis.axis n a) = AtWidth.view n (L.axiom (L.vx a))
    check (Basis.commuteZ n a b) = AtWidth.view n (L.axiom (L.zz a b))
    check (Basis.sign n) = AtWidth.view n (L.axiom L.sign)

  sound : ∀ {m n} {f g : C.Circuit m n} → f ≈ g → f ≃ g
  sound = J.sound Rules check

  -- Rotation-based expansion, with symmetric CZ oriented toward the target.
  -- Halving is applied to raw parameters, before taking phases modulo 2π.
  module Rotations (half-neg : ∀ a → half (neg a) ≈θ neg (half a)) where
    module Aux = Ref.Presentation Euler
    module P = Aux.In Aux.Rules
    module D₁ = P.Proof coeff data₀ half-neg P.T.axiom
    module H₁ = Target.With coeff Euler data₀
    private
      valid : J.Valid Aux.Rules
      valid (Aux.core p) = check p
      valid (Aux.hh n) = H₁.HH n
      valid (Aux.swap n a) = H₁.swap n a
      valid (Aux.fix n a) = H₁.fix n a
      valid (Aux.echo n t) = H₁.echo n t

    sound-rotations : ∀ {i j} {f g : C.Circuit i j} → f P.T.≈ g → f ≃ g
    sound-rotations = J.sound Aux.Rules valid

    semantics : ∀ n w → J.eval (λⁿ n w) ∼ CM.lift n (K.Sem.eval w)
    semantics n w = M.trans (sound-rotations (D₁.bridge n w)) (Check.correct n w)

    -- The obligation for QC/Aᵤ is to supply its derivations of the
    -- auxiliary equations. Neither soundness nor completeness of R
    -- is assumed here.
    module Transfer (R : C.Rule) (prior : Aux.In.Admits R) where
      module T = C.Theory R
      module Proof = Aux.In.Proof R coeff data₀ half-neg prior
      module Compiled = Over R (λ p → prior (Aux.core p))

      theorem3-33 : ∀ n u v → λⁿ n u ≃ λⁿ n v → λⁿ n u T.≈ λⁿ n v
      theorem3-33 n u v eq =
        T.trans (Proof.bridge n u)
          (T.trans (Compiled.complete-expanded n u v on-compiled)
                   (T.sym (Proof.bridge n v)))
        where
        on-compiled = M.trans (M.sym (sound-rotations (D₁.bridge n u)))
                     (M.trans eq (sound-rotations (D₁.bridge n v)))

    -- The local auxiliary presentation has a concrete proof in both
    -- directions for all shared control counts and all four gate families.
    complete-rotations : ∀ n u v → λⁿ n u ≃ λⁿ n v → λⁿ n u P.T.≈ λⁿ n v
    complete-rotations = Transfer.theorem3-33 Aux.Rules P.T.axiom

    -- Corollary 3.32, including the scalar on the active sector.
    module EulerLaw where
      open import Relation.Binary.PropositionalEquality using (_≡_)
      controlled-euler : ∀ n a b c {s i j k} → Euler a b c ≡ (s , i , j , k)
        → λⁿ n (X a • Z b • X c) P.T.≈ λⁿ n (zxz s i j k)
      controlled-euler n a b c e = complete-rotations n _ _
        (M.trans (semantics n (X a • Z b • X c))
         (M.trans (Check.lift-proof n (K.B.axiom (K.B.euler a b c e)))
                  (M.sym (semantics n _))))
