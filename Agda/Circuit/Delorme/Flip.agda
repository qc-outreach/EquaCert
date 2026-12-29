{-# OPTIONS --safe --cubical-compatible #-}

-- Conjugating by a half turn reverses the opposite axis rotation.
-- Its scalar phase survives, which matters under further controls.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)

module Circuit.Delorme.Flip (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Data.Vec.Base using ([] ; _∷_)
open import Data.Bool.Base using (false ; true)
open import Circuit.Semantics.Matrices S
import Circuit.Delorme.Evaluate A neg half π S as E
import Circuit.Delorme.Detect A neg half π S as Detect
import Circuit.Delorme.Sound A neg half π S as Sound
open E using (module Q)
open CommutativeSemiring S

module Sem (coeff : Q.Coefficients) where
  open E.Sem coeff
  open Q.Coefficients coeff renaming (phase to χ)
  module D = Detect.Sem coeff
  module M = QS.V

  -- Both sides are diag(χ(t),1). Read the entries independently.
  flip : D.Observations → (∀ a → χ a * χ (neg a) ≈ 1#)
       → ∀ t → (X π • Z t • X π) ≃ (P t • Z (neg t))
  flip obs inv t = M.trans (M.seq (D.pauli obs)
       (M.seq (M.refl {f = eval (Z t)}) (D.pauli obs))) entries
    where
      O I : B 1
      O = false ∷ []
      I = true ∷ []

      left₀ : ∀ j → (QS.X ≫ eval (Z t) ≫ QS.X) O j ≈ χ t * QS.X I j
      left₀ j = trans (D.flip₀ (eval (Z t) ≫ QS.X) j) (D.row₁ t QS.X j)

      left₁ : ∀ j → (QS.X ≫ eval (Z t) ≫ QS.X) I j ≈ QS.X O j
      left₁ j = trans (D.flip₁ (eval (Z t) ≫ QS.X) j) (D.row₀ t QS.X j)

      entries : QS.X ≫ eval (Z t) ≫ QS.X ∼ eval (P t • Z (neg t))
      entries (false ∷ []) j = trans (left₀ j)
        (trans (*-cong refl (same j)) (sym (D.scalar t (eval (Z (neg t))) O j)))
        where
          same : ∀ j → QS.X I j ≈ eval (Z (neg t)) O j
          same (false ∷ []) = refl
          same (true ∷ []) = refl
      entries (true ∷ []) (false ∷ []) = trans (left₁ O)
        (sym (trans (D.scalar t (eval (Z (neg t))) I O) (zeroʳ _)))
      entries (true ∷ []) (true ∷ []) = trans (left₁ I)
        (sym (trans (D.scalar t (eval (Z (neg t))) I I) (inv t)))

  -- Conjugate the preceding identity by H. This exchanges Z and X
  -- and commutes with the scalar, so no additional phase law is used.
  dual : D.Observations → (∀ a → χ a * χ (neg a) ≈ 1#)
       → ∀ t → (Z π • X t • Z π) ≃ (P t • X (neg t))
  dual obs inv t = M.trans (M.sym lhs)
    (M.trans (H.cong {eval (X π • Z t • X π)} {eval (P t • Z (neg t))}
                       (flip obs inv t)) rhs)
    where
      module Alg = Sound.Algebra model
      module H = Alg.Conjugate D.H D.HH

      pair : ∀ f g h l → H.C (eval f) ∼ eval h → H.C (eval g) ∼ eval l
           → H.C (eval (f • g)) ∼ eval (h • l)
      pair f g h l = H.map-pair {eval f} {eval g} {eval h} {eval l}

      lhs : H.C (eval (X π • Z t • X π)) ∼ eval (Z π • X t • Z π)
      lhs = pair (X π) (Z t • X π) (Z π) (X t • Z π)
        (H.twice (eval (Z π)))
        (pair (Z t) (X π) (X t) (Z π) M.refl (H.twice (eval (Z π))))

      rhs : H.C (eval (P t • Z (neg t))) ∼ eval (P t • X (neg t))
      rhs = pair (P t) (Z (neg t)) (P t) (X (neg t))
        (H.fixed {eval (P t)}
          (Alg.central (λ g i j → *-identityˡ (g i j)) D.H (QS.image (Q.scalar t)))) M.refl
