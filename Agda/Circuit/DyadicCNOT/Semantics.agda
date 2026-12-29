{-# OPTIONS --cubical-compatible --safe #-}

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Semantics (κ₀ : ℕ) where

open import Algebra.Bundles using (Monoid)
open import Data.Bool using (Bool ; true ; false ; not ; _xor_ ; if_then_else_)
open import Data.Nat using (ℕ ; zero ; suc) renaming (_+_ to _+ℕ_)
open import Data.Product using (_×_ ; _,_ ; proj₁ ; proj₂)
open import Data.Vec using (Vec ; [] ; _∷_ ; _++_)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality as Eq using (_≡_)

import Data.Bool.Properties as BoolP
import Data.Product.Properties as ProdP
import Data.Vec.Properties as VecP

open import Notations using (₁₊ ; ₂₊)

open import Circuit.DyadicCNOT.Residue κ₀ public

private
  variable
    k m n : ℕ

------------------------------------------------------------------------
-- Operators

Bits : ℕ → Set
Bits n = Vec Bool n

-- x ↦ (f x , p x).
Op : ℕ → Set
Op n = Bits n → Bits n × Residue

Idₒ : Op n
Idₒ x = x , 𝟘

-- Composition in operator order: N first, then M.
infixr 7 _⊙_

_⊙_ : Op n → Op n → Op n
(M ⊙ N) x = proj₁ (M (proj₁ (N x))) , proj₂ (N x) + proj₂ (M (proj₁ (N x)))

-- Pointwise equality.
infix 4 _≐_

_≐_ : Op n → Op n → Set
M ≐ N = ∀ x → M x ≡ N x

≐-refl : (M : Op n) → M ≐ M
≐-refl M x = Eq.refl

≐-sym : {M N : Op n} → M ≐ N → N ≐ M
≐-sym e x = Eq.sym (e x)

≐-trans : {M N P : Op n} → M ≐ N → N ≐ P → M ≐ P
≐-trans e f x = Eq.trans (e x) (f x)

⊙-cong : {M M' N N' : Op n} → M ≐ M' → N ≐ N' → (M ⊙ N) ≐ (M' ⊙ N')
⊙-cong {M = M} {M'} {N} {N'} e f x
  rewrite f x | e (proj₁ (N' x)) = Eq.refl

⊙-assoc : (M N P : Op n) → ((M ⊙ N) ⊙ P) ≐ (M ⊙ (N ⊙ P))
⊙-assoc M N P x = Eq.cong₂ _,_ Eq.refl
  (Eq.sym (+-assoc (proj₂ (P x)) (proj₂ (N (proj₁ (P x)))) _))

⊙-identityˡ : (M : Op n) → (Idₒ ⊙ M) ≐ M
⊙-identityˡ M x = Eq.cong₂ _,_ Eq.refl (+-identityʳ (proj₂ (M x)))

⊙-identityʳ : (M : Op n) → (M ⊙ Idₒ) ≐ M
⊙-identityʳ M x = Eq.cong₂ _,_ Eq.refl (+-identityˡ (proj₂ (M x)))

-- The monoid of operators on n wires, under pointwise equality.
Op-monoid : ℕ → Monoid 0ℓ 0ℓ
Op-monoid n = record
  { Carrier = Op n
  ; _≈_     = _≐_
  ; _∙_     = _⊙_
  ; ε       = Idₒ
  ; isMonoid = record
    { isSemigroup = record
      { isMagma = record
        { isEquivalence = record
          { refl  = λ {M} → ≐-refl M
          ; sym   = λ {M} {N} → ≐-sym {M = M} {N}
          ; trans = λ {M} {N} {P} → ≐-trans {M = M} {N} {P} }
        ; ∙-cong = λ {M} {M'} {N} {N'} → ⊙-cong {M = M} {M'} {N} {N'} }
      ; assoc = ⊙-assoc }
    ; identity = ⊙-identityˡ , ⊙-identityʳ }
  }

------------------------------------------------------------------------
-- The gates

-- The scalar: a phase on every input.
ωₒ : Op n
ωₒ x = x , 𝟙

-- On wire 0.
Xₒ Tₒ : Op (₁₊ n)
Xₒ (a ∷ x) = not a ∷ x , 𝟘
Tₒ (a ∷ x) = a ∷ x , (if a then 𝟙 else 𝟘)

-- On wires 0 and 1: CNOT's control is wire 1, its target wire 0.
CNOTₒ SWAPₒ : Op (₂₊ n)
CNOTₒ (t ∷ c ∷ x) = (c xor t) ∷ c ∷ x , 𝟘
SWAPₒ (a ∷ b ∷ x) = b ∷ a ∷ x , 𝟘

------------------------------------------------------------------------
-- Shifting an operator up a wire, and embedding one on the bottom wires

up : Op n → Op (₁₊ n)
up M (a ∷ x) = a ∷ proj₁ (M x) , proj₂ (M x)

up-cong : {M N : Op n} → M ≐ N → up M ≐ up N
up-cong e (a ∷ x) rewrite e x = Eq.refl

up-⊙ : (M N : Op n) → up (M ⊙ N) ≐ (up M ⊙ up N)
up-⊙ M N (a ∷ x) = Eq.refl

up-Id : up (Idₒ {n}) ≐ Idₒ
up-Id (a ∷ x) = Eq.refl
