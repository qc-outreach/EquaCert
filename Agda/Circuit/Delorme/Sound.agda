{-# OPTIONS --safe --cubical-compatible #-}

-- Soundness of the Delorme one-wire presentation, with exact scalars.
-- Euler is required in only one direction. Conjugation derives its dual.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Sound (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
import Circuit.Delorme.Base A neg half π as Base
import Circuit.Delorme.Evaluate A neg half π S as Evaluate
open import Data.Product.Base using (_×_ ; _,_)
open import Data.Vec.Base using ([])
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Circuit.Semantics.Model using (Model)
open import Circuit.Semantics.Matrices S hiding (B)
import Circuit.Control.BlockControl S as Control
import Circuit.Pilots.Qubit S A as Q

-- Keep the structural proofs independent of the matrix representation.
module Algebra (M : Model) where
  open Model M
  scalar : Hom 0 0 → Hom 1 1
  scalar s = s ⊕ unit {1}
  fuse : ∀ {s t u : Hom 0 0} → s ∙ t ≈ u → scalar s ∙ scalar t ≈ scalar u
  fuse e = trans (sym interchange) (par e left-unit)
  -- The matrix model validates the left tensor unitor by 1 * x = x.
  central : (∀ (f : Hom 1 1) → unit {0} ⊕ f ≈ f)
          → ∀ f s → f ∙ scalar s ≈ scalar s ∙ f
  central unitor f s = trans (seq (sym (unitor f)) refl)
    (trans (sym interchange)
    (trans (par (trans left-unit (sym right-unit))
                (trans right-unit (sym left-unit)))
    (trans interchange (seq refl (unitor f)))))
  module Conjugate (H : Hom 1 1) (HH : H ∙ H ≈ unit) where
    C : Hom 1 1 → Hom 1 1
    C f = H ∙ f ∙ H
    cong : ∀ {f g} → f ≈ g → C f ≈ C g
    cong p = seq refl (seq p refl)
    neutral : ∀ {f} → f ≈ unit → C f ≈ unit
    neutral p = trans (seq refl (trans (seq p refl) left-unit)) HH
    remove : ∀ (f : Hom 1 1) → H ∙ H ∙ f ≈ f
    remove f = trans (sym assoc) (trans (seq HH refl) left-unit)
    twice : ∀ f → C (C f) ≈ f
    twice f = trans (seq refl assoc)
      (trans (remove ((f ∙ H) ∙ H))
        (trans assoc (trans (seq refl HH) right-unit)))
    fixed : ∀ {f} → H ∙ f ≈ f ∙ H → C f ≈ f
    fixed p = trans (sym assoc) (trans (seq p refl)
      (trans assoc (trans (seq refl HH) right-unit)))
    product : ∀ f g → C f ∙ C g ≈ C (f ∙ g)
    product f g = trans assoc (seq refl
      (trans assoc (trans (seq refl (remove (g ∙ H))) (sym assoc))))
    map-pair : ∀ {f g h k} → C f ≈ h → C g ≈ k → C (f ∙ g) ≈ h ∙ k
    map-pair {f} {g} p q = trans (sym (product f g)) (seq p q)
module Sem (coeff : Q.Coefficients)
           (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  open CommutativeSemiring S using (_≈_ ; *-identityˡ)
  module B = Base.WithEuler Euler
  module EV = Evaluate.Sem coeff
  open EV using (eval ; _≃_)
  open EV.QS using (image ; checked ; module V)
  module Alg = Algebra model
  module H = Alg.Conjugate (image Q.H) (checked Q.HH)

  record Conditions : Set where
    field
      respect : ∀ {a b} → a ≈θ b → Q.Coefficients.phase coeff a ≈ Q.Coefficients.phase coeff b
      euler : ∀ a b c {s i j k} → Euler a b c ≡ (s , i , j , k)
            → (X a • Z b • X c) ≃ zxz s i j k

  private
    commute : ∀ f a → f ≫ eval (P a) ∼ eval (P a) ≫ f
    commute f a = Alg.central (λ g i j → *-identityˡ (g i j)) f (image (Q.scalar a))

    rename : Conditions → ∀ {a b} → a ≈θ b → image (Q.scalar a) ∼ image (Q.scalar b)
    rename c p [] [] = Conditions.respect c p

    valid : Conditions → ∀ {u v} → B.Laws u v → u ≃ v
    valid c B.p₀ = V.trans (V.par (checked Q.global₀) V.refl) (V.tensor-id {0} {1})
    valid c B.z₀ = checked Q.P₀
    valid c B.x₀ = H.neutral (checked Q.P₀)
    valid c (B.p+ a b) = Alg.fuse {image (Q.scalar a)} {image (Q.scalar b)}
                               (checked (Q.global a b))
    valid c (B.z+ a b) = checked (Q.fuse a b)
    valid c (B.x+ a b) = V.trans (H.product (eval (Z a)) (eval (Z b)))
                                  (H.cong (checked (Q.fuse a b)))
    valid c (B.pθ p) = V.par (rename c p) V.refl
    valid c (B.zθ p) = Control.respect V.refl (rename c p)
    valid c (B.xθ {a} {b} p) = H.cong {eval (Z a)} {eval (Z b)} (valid c (B.zθ p))
    valid c (B.central g a) = commute (eval [ g ]ʷ) a
    valid c (B.expand a) = V.refl
    valid c (B.euler a b d p) = Conditions.euler c a b d p

  sound : Conditions → ∀ {u v} → u B.≈ v → u ≃ v
  sound c (B.axiom p) = valid c p
  sound c B.refl = V.refl
  sound c (B.sym p) = V.sym (sound c p)
  sound c (B.trans p q) = V.trans (sound c p) (sound c q)
  sound c (B.cong p q) = V.seq (sound c p) (sound c q)
  sound c (B.assoc {u} {v} {w}) = associate (eval u) (eval v) (eval w)
  sound c B.left-unit = V.left-unit
  sound c B.right-unit = V.right-unit

  dual : Conditions → ∀ a b c {s i j k} → Euler a b c ≡ (s , i , j , k)
       → (Z a • X b • Z c) ≃ xzx s i j k
  dual d a b c {s} {i} {j} {k} eq = V.trans (V.sym lhs)
    (V.trans (H.cong (Conditions.euler d a b c eq)) rhs)
    where
    pair : ∀ f g h l → H.C (eval f) ∼ eval h → H.C (eval g) ∼ eval l
         → H.C (eval (f • g)) ∼ eval (h • l)
    pair f g h l = H.map-pair {eval f} {eval g} {eval h} {eval l}

    lhs : H.C (eval (X a • Z b • X c)) ∼ eval (Z a • X b • Z c)
    lhs = pair (X a) (Z b • X c) (Z a) (X b • Z c)
         (H.twice (eval (Z a))) (pair (Z b) (X c) (X b) (Z c) V.refl (H.twice (eval (Z c))))

    rhs : H.C (eval (zxz s i j k)) ∼ eval (xzx s i j k)
    rhs = pair (P s) (Z i • X j • Z k) (P s) (X i • Z j • X k)
            (H.fixed {eval (P s)} (commute (image Q.H) s))
            (pair (Z i) (X j • Z k) (X i) (Z j • X k) V.refl
              (pair (X j) (Z k) (Z j) (X k) (H.twice (eval (Z j))) V.refl))
