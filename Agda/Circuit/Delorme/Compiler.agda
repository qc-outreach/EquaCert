{-# OPTIONS --safe --cubical-compatible #-}

open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Compiler (A : Monoid 0ℓ 0ℓ)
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

import Circuit.Delorme.Ladder A neg half π S as Ladder
import Circuit.Delorme.Pad A neg half π S as Pad
import Circuit.Delorme.Derivation A neg half π S as Derivation
open import Circuit.Delorme.Projection A neg half π using (sector)
open import Data.Bool.Base using (true ; false)
open import Circuit.Semantics.Matrices S hiding (B)
import Circuit.Control.ControlledMatrix S as CM
import Circuit.Control.BlockControl S as Block
open Block using (branch)

-- Check the actual expansion by matrix multiplication. The interpretation
-- of compile is not defined by the control matrix we want to obtain.
module With (coeff : Q.Coefficients)
            (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (data₀ : Coeff.For.Data coeff Euler) where
  module K = Coeff.For coeff Euler
  module H = K.Build data₀
  module Q₁ = K.Sem.QS
  module J = Q₁.I
  module M = Q₁.V
  module P₁ = Pad.Sem coeff
  module L = Ladder.Sem coeff
  module At = Derivation.At
  open L using (target)
  open K.Sem using (eval)

  short-ok : ∀ w → J.eval (short w) ∼ eval w
  short-ok ε = M.refl
  short-ok [ phase a ]ʷ = M.refl
  short-ok [ z a ]ʷ = M.refl
  short-ok [ x a ]ʷ = M.refl
  short-ok [ rx a ]ʷ = M.refl
  short-ok (u • v) = M.seq (short-ok u) (short-ok v)

  target² : ∀ n → target n ≫ target n ∼ δ
  target² 0 = Q₁.XX
  target² (suc n) = M.trans (Block.compose (target n) (target n) (target n) (target n))
    (M.trans (Block.respect (target² n) (target² n)) Block.idle)

  -- The outer CXs cancel in every disabled sector. Only the active
  -- block is conjugated, and X(π) agrees exactly with Pauli X.
  conjugate : ∀ n f → target n ≫ CM.lift n f ≫ target n ∼
    CM.lift n (eval (X π) ≫ f ≫ eval (X π))
  conjugate 0 f =
    let flip = M.sym (K.D.pauli H.observations) in
    M.seq flip (M.seq (M.refl {f = f}) flip)
  conjugate (suc n) f = M.trans (M.seq (M.refl {f = target (suc n)}) (Block.compose δ (CM.lift n f) (target n) (target n)))
    (M.trans (Block.compose (target n) (target n) (δ ≫ target n) (CM.lift n f ≫ target n))
      (Block.respect (M.trans (M.seq (M.refl {f = target n}) (M.left-unit {f = target n})) (target² n)) (conjugate n f)))

  view : ∀ n → D → Mat (suc (suc n)) (suc (suc n))
  view n d = branch (CM.lift n (eval (sector false d))) (CM.lift n (eval (sector true d)))

  -- Induction hypothesis for a strictly smaller number of controls.
  Correct : ℕ → Set
  Correct n = ∀ w → J.eval (compile n w) ∼ CM.lift n (eval w)

  blocks : ∀ n → Correct n → ∀ d → J.eval (At.read n d) ∼ view n d
  blocks n ih ε = M.trans (M.sym Block.idle)
     (Block.respect (M.sym (CM.idle n)) (M.sym (CM.idle n)))
  blocks n ih [ plain w ]ʷ =
    M.trans (M.par (M.refl {f = δ {1}}) (ih w)) (L.parallel _)
  blocks n ih [ guard a ]ʷ =
    M.trans (P₁.padZ n a (compile n (Z a)) (ih (Z a))) (Block.respect (M.sym (CM.idle n)) M.refl)
  blocks n ih [ parity w ]ʷ =
    M.trans (M.seq (L.correct n) (M.seq plain-ok (L.correct n)))
      (M.trans (M.seq (M.refl {f = branch δ (target n)}) (Block.compose r r δ (target n)))
        (M.trans (Block.compose δ (target n) (r ≫ δ) (r ≫ target n))
          (Block.respect (M.trans (M.left-unit {f = r ≫ δ}) (M.right-unit {f = r})) (conjugate n (eval w)))))
    where
    r = CM.lift n (eval w)
    plain-ok : J.eval (At.read n (U w)) ∼ view n (U w)
    plain-ok = M.trans (M.par (M.refl {f = δ {1}}) (ih w)) (L.parallel _)
  blocks n ih (d • e) = M.trans (M.seq (blocks n ih d) (blocks n ih e))
    (M.trans (Block.compose
      (CM.lift n (eval (sector false d))) (CM.lift n (eval (sector true d)))
      (CM.lift n (eval (sector false e))) (CM.lift n (eval (sector true e)))) (Block.respect
      (CM.compose n (eval (sector false d)) (eval (sector false e)))
      (CM.compose n (eval (sector true d)) (eval (sector true e)))))

  lift-proof : ∀ n {u v} → u K.B.≈ v → CM.lift n (eval u) ∼ CM.lift n (eval v)
  lift-proof n {u} {v} p =
    CM.preserve n {eval u} {eval v} (K.T.sound (K.Data.conditions data₀) p)

  correct : ∀ n → Correct n
  correct 0 = short-ok
  correct (suc n) w = M.trans (blocks n (correct n) (expand w)) (Block.respect
    (M.trans (lift-proof n (H.Proof.R.disabled w)) (CM.idle n))
    (lift-proof n (H.Proof.R.enabled w)))

  -- Matrix equality of compiled circuits reflects exact target equality.
  reflect : ∀ n u v → J.eval (compile n u) ∼ J.eval (compile n v) → u K.Sem.≃ v
  reflect n u v e = CM.reflect n {eval u} {eval v}
    (M.trans (M.sym (correct n u)) (M.trans e (correct n v)))
