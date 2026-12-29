{-# OPTIONS --safe --cubical-compatible #-}

-- Regression tests for exact phases. Only P, Z and X are periodic in
-- these rules. Reducing the argument of R before halving it would lose
-- the relative phase when one or more controls are present.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Examples (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product.Base using (_×_)
open import Data.Nat.Base using (suc)
open import Data.Bool.Base using (false)
open import Data.Vec.Base using ([] ; _∷_)
open import Relation.Nullary using (¬_)
import Circuit.Delorme.Auxiliary A neg half π S as Result
import Circuit.Delorme.Circuit A neg half π S as Code
import Circuit.Delorme.Coefficients A neg half π S as Coeff
open Code using (module C ; module Q ; compile ; guardZ)

module Test (coeff : Q.Coefficients)
            (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle)
            (data₀ : Coeff.For.Data coeff Euler) where
  module T = Result.Theorem coeff Euler data₀
  module B = T.K.B
  module M = Monoid A
  module F = CommutativeSemiring S
  open T.K.Data data₀ using (period ; inverse)
  open Q.Coefficients coeff renaming (phase to χ)
  open C.Theory T.Basis.Rules

  τ = π +θ π

  empty : ∀ n → compile n ε ≈ C.id
  empty n rewrite Code.unit n = refl

  z-period : ∀ n → compile n (Z τ) ≈ C.id
  z-period n = trans (T.controlled n (Z τ) ε (T.Check.lift-proof n
    (B.trans (B.axiom (B.zθ period)) (B.axiom B.z₀)))) (empty n)

  module Rotation (half-turn : half τ ≈θ π) where
    -- Negation of this particular half turn needs no congruence
    -- assumption on the halving operation.
    negative : neg (half τ) ≈θ π
    negative = M.trans (M.sym (M.identityˡ _))
      (M.trans (M.∙-cong (M.sym (M.trans (M.∙-cong M.refl half-turn) period)) M.refl)
      (M.trans (M.assoc _ _ _) (M.trans (M.∙-cong M.refl (inverse _)) (M.identityʳ π))))

    r-phase : ∀ n → compile n (R τ) ≈ compile n (P π)
    r-phase n = T.controlled n (R τ) (P π) (T.Check.lift-proof n
      (B.trans (B.axiom (B.expand τ))
        (B.trans (B.cong (B.axiom (B.pθ negative))
                         (B.trans (B.axiom (B.xθ period)) (B.axiom B.x₀)))
                 B.right-unit)))

    on-controls : ∀ n → compile (suc n) (R τ) ≈ guardZ n π
    on-controls n = r-phase (suc n)

    -- Reflect a hypothetical derivation back to one entry of the
    -- active block. This also covers zero controls with exact scalars.
    nontrivial : ¬ (χ π F.≈ F.1#) → ∀ n → ¬ (compile n (R τ) ≈ C.id)
    nontrivial neq n p = neq (F.trans (F.sym (F.*-identityʳ _))
      (T.Check.reflect n (P π) ε (T.sound
        (trans (sym (r-phase n)) (trans p (sym (empty n)))))
        (false ∷ []) (false ∷ [])))
