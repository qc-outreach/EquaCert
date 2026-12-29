{-# OPTIONS --safe #-}

-- Exact diagonal phases, one label per computational basis state.
-- Take the monoid of unit complex numbers for ordinary diagonal unitaries,
-- or the additive group of half turns for the sign example below.
module Circuit.Control.Diagonal where

open import Algebra.Bundles using (CommutativeMonoid ; CommutativeRing)
import Algebra.Properties.CommutativeSemigroup as Props
open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Data.Nat.Base using (ℕ ; _+_ ; suc)
open import Data.Vec.Base using (Vec ; [] ; _∷_ ; take ; drop)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_ ; refl)
open import Circuit.Semantics.Model using (Model)
open import Circuit.Control.Control using (Choice ; module Extend)
import Circuit.Semantics.Weights as W

module Phases (M : CommutativeMonoid 0ℓ 0ℓ) where
  module A = CommutativeMonoid M
  private variable
    m n p q : ℕ

  data Arrow : ℕ → ℕ → Set where
    diag : (Vec Bool n → A.Carrier) → Arrow n n

  entry : Arrow m n → Vec Bool m → A.Carrier
  entry (diag f) = f

  compose : Arrow m n → Arrow n p → Arrow m p
  compose (diag f) (diag g) = diag (λ x → f x A.∙ g x)

  tensor : Arrow m n → Arrow p q → Arrow (m + p) (n + q)
  tensor {m} (diag f) (diag g) = diag (λ x → f (take m x) A.∙ g (drop m x))

  model : Model
  model = record
    { Hom = Arrow
    ; _≈_ = λ f g → ∀ x → entry f x A.≈ entry g x
    ; unit = diag (λ _ → A.ε)
    ; _∙_ = compose
    ; _⊕_ = tensor
    ; refl = λ x → A.refl
    ; sym = λ e x → A.sym (e x)
    ; trans = λ e e′ x → A.trans (e x) (e′ x)
    ; seq = λ { {f = diag f} {diag g} {diag h} {diag k} e e′ x →
        A.∙-cong (e x) (e′ x) }
    ; par = λ { {m = m} {f = diag f} {diag g} {diag h} {diag k} e e′ x →
        A.∙-cong (e (take m x)) (e′ (drop m x)) }
    ; assoc = λ { {f = diag f} {diag g} {diag h} x → A.assoc (f x) (g x) (h x) }
    ; left-unit = λ { {f = diag f} x → A.identityˡ (f x) }
    ; right-unit = λ { {f = diag f} x → A.identityʳ (f x) }
    ; tensor-id = λ x → A.identityˡ A.ε
    ; interchange = λ { {i = i} {f = diag f} {diag g} {diag h} {diag t} x →
        Props.medial A.commutativeSemigroup (f (take i x)) (g (take i x))
          (h (drop i x)) (t (drop i x)) }
    }

  mux : Arrow n n → Arrow n n → Arrow (suc n) (suc n)
  mux f g = diag λ { (false ∷ xs) → entry f xs ; (true ∷ xs) → entry g xs }

  choice : Choice model
  choice = record
    { choose = mux
    ; cong = λ { p q (false ∷ xs) → p xs ; p q (true ∷ xs) → q xs }
    ; idle = λ { (false ∷ xs) → A.refl ; (true ∷ xs) → A.refl }
    ; compose = λ { {f = diag f} {diag g} {diag h} {diag k} (false ∷ xs) → A.refl
                  ; {f = diag f} {diag g} {diag h} {diag k} (true ∷ xs) → A.refl }
    }

-- Two levels of coherent control turn a minus sign into Z, then CZ.
module Signs where
  open Phases (CommutativeRing.+-commutativeMonoid xor-∧-commutativeRing)
  open W.Signs using (Gate ; R ; minus ; twice)
  module L = Extend Gate R
  image : ∀ {m n} → Gate m n → Arrow m n
  image minus = diag (λ _ → true)
  module S = L.Semantics model image (λ { twice _ → refl }) choice
  module LL = Extend L.Gate L.Rules
  module SS = LL.Semantics model S.action S.check choice

  Z = L.control (L.A.box minus)
  CZ = LL.control Z

  phase : ∀ b c → entry (SS.I.eval CZ) (b ∷ c ∷ []) ≡ (b Data.Bool.Base.∧ c)
  phase false c = refl
  phase true false = refl
  phase true true = refl

  cancel-Z : (Z L.C.▷ Z) L.T.≈ L.C.id
  cancel-Z = L.T.trans (L.control-seq _ _)
    (L.T.trans (L.control-cong (L.B.axiom twice)) L.control-id)

  cancel-CZ : (CZ LL.C.▷ CZ) LL.T.≈ LL.C.id
  cancel-CZ = LL.T.trans (LL.control-seq _ _)
    (LL.T.trans (LL.control-cong cancel-Z) LL.control-id)
