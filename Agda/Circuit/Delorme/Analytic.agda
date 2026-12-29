{-# OPTIONS --safe --cubical-compatible #-}

-- All data for the controlled one-qubit theorem comes from the same
-- signature as Delorme.realComplex. The model includes the two-by-two basis
-- and Euler identities. It assumes no controlled equations or derivations.
open import Circuit.Delorme.AnalyticModel using (AnalyticModel)
module Circuit.Delorme.Analytic (m : AnalyticModel) where

open AnalyticModel m
open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Vec.Base using ([] ; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; cong ; cong₂ ; sym ; trans)
open import Circuit.Delorme.Scalars m using (A ; S ; coeff ; roots ; module Q)
open import Circuit.Delorme.Language A neg half pi using (P ; X ; Z ; _•_ ; zxz)
open import Circuit.Semantics.Matrices S using (B ; Mat ; _≫_)
import Circuit.Delorme.Coefficients as Coeff
module K = Coeff.For A neg half pi S coeff euler
open K.Sem using (eval ; _≃_)

-- At width one the sum over bit vectors has exactly two terms.
-- The first coordinate is the input, so composition preserves order.
private
  bit : B 1 → Bool
  bit (i ∷ []) = i

  Represents : Two → Mat 1 1 → Set
  Represents f g = ∀ i j → entry f (bit i) (bit j) ≡ g i j

  compose : ∀ {f g x y} → Represents f x → Represents g y →
            Represents (mm f g) (x ≫ y)
  compose {f} {g} p q i j = trans (product f g (bit i) (bit j))
    (cong₂ plus (cong₂ times (p i (false ∷ [])) (q (false ∷ []) j))
                (cong₂ times (p i (true ∷ [])) (q (true ∷ []) j)))

  hadamard : Represents had (Q.Semantics.image coeff Q.H)
  hadamard (false ∷ []) (false ∷ []) = h00
  hadamard (false ∷ []) (true ∷ []) = h01
  hadamard (true ∷ []) (false ∷ []) = h10
  hadamard (true ∷ []) (true ∷ []) = h11

  diagonal : ∀ a → Represents (zGate a) (eval (Z a))
  diagonal a (false ∷ []) (false ∷ []) = z00 a
  diagonal a (false ∷ []) (true ∷ []) = z01 a
  diagonal a (true ∷ []) (false ∷ []) = z10 a
  diagonal a (true ∷ []) (true ∷ []) = z11 a

  scalar : ∀ a → Represents (scalarGate a) (eval (P a))
  scalar a (false ∷ []) (false ∷ []) = p00 a
  scalar a (false ∷ []) (true ∷ []) = p01 a
  scalar a (true ∷ []) (false ∷ []) = p10 a
  scalar a (true ∷ []) (true ∷ []) = p11 a

  rotate : ∀ a → Represents (xGate a) (eval (X a))
  rotate a rewrite basis a = compose hadamard (compose (diagonal a) hadamard)

-- Transfer Definition 3.6 at each entry. The scalar is included in
-- the right hand side before any control is introduced.
euler-sound : ∀ a b c {s i j k} → euler a b c ≡ (s , i , j , k) →
              (X a • Z b • X c) ≃ zxz s i j k
euler-sound a b c {s} {i} {j} {k} eq (u ∷ []) (v ∷ []) =
  trans (sym (compose (rotate a) (compose (diagonal b) (rotate c)) (u ∷ []) (v ∷ [])))
    (trans (cong (λ f → entry f u v) (conversion a b c s i j k eq))
           (compose (scalar s) (compose (diagonal i) (compose (rotate j) (diagonal k))) (u ∷ []) (v ∷ [])))

-- Phase equality defines the angle setoid, so respect and faithfulness
-- both act by identity. The winding witnesses justify raw relabelling.
data₀ : K.Data
data₀ = record
  { conditions = record { respect = λ eq → eq ; euler = euler-sound }
  ; faithful = λ eq → eq
  ; inverse = λ a → cong chi (inverse a)
  ; double = λ a → cong chi (double a)
  ; period = period
  ; sign = sign
  ; roots = roots }
