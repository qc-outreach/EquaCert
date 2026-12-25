{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Typed.Delorme (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Typed.Delorme.Language A neg half π
open import Data.Product using (Σ ; _×_ ; _,_ ; ∃ ; ∃₂ ; proj₁ ; proj₂)

open import Data.Nat.Base using (ℕ ; suc)
import Typed.Delorme.Circuit A neg half π S as Code
open Code using (module C ; module Q ; compile ; cx ; guardZ ; short)
open import Typed.Delorme.Step A neg half π
open import Typed.Delorme.Expand A neg half π using (expand)
import Typed.Delorme.Bridge A neg half π as Bridge
import Typed.Delorme.Coefficients A neg half π S as Coeff

-- Delorme, Wielding Quantum Circuits, §3.2.4 (Theorem 3.33).
-- See docs/DELORME.md for the precise scope and the remaining work
-- to instantiate the real coefficients and eliminate the auxiliary laws.
import Typed.Delorme.Derivation A neg half π S as Derivation
import Typed.Delorme.Compiler A neg half π S as Compiler
import Typed.BlockControl S as Block
import Typed.ControlledMatrix S as CM
open import Typed.Matrices S hiding (B)
open import Data.Bool.Base using (true ; false)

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
