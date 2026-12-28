{-# OPTIONS --safe #-}

-- Independent number-phase shifts on finitely many optical modes.
-- Occupations are unbounded. Equality compares diagonal coefficients on
-- the number basis, with no beam splitters or Hilbert-space completion.
module Circuit.Pilots.Optics where

open import Algebra.Bundles using (CommutativeMonoid ; CommutativeRing)
import Algebra.Construct.Pointwise as Pointwise
import Algebra.Properties.CommutativeMonoid.Mult as Mult
import Algebra.Properties.CommutativeSemigroup as Props
open import Data.Bool.Base using (true ; false)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Data.Fin.Base using (Fin ; zero ; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec ; [] ; _∷_ ; replicate)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_ ; refl)
open import Word.Base using (Word ; [_]ʷ ; ε ; _•_)
import Circuit.Parameterised.PhaseWords

-- For multiplicative unit phases, k × a is the monoid power a^k.
module Shifts (M : CommutativeMonoid 0ℓ 0ℓ) where
  module A = CommutativeMonoid M
  open Mult M using (_×_ ; ×-congʳ ; ×-distrib-+ ; ×-homo-1)
  open Props A.commutativeSemigroup using (medial)
  module W (n : ℕ) = Circuit.Parameterised.PhaseWords.Phases (Pointwise.monoid (Fin n) A.monoid)

  private variable
    n : ℕ

  Layer : ℕ → Set
  Layer n = Fin n → A.Carrier

  -- The layer leaves the occupation vector fixed. Its coefficient is
  -- the product of each mode's phase raised to that mode's occupation.
  coeff : Layer n → Vec ℕ n → A.Carrier
  coeff a []       = A.ε
  coeff a (k ∷ ks) = (k × a zero) A.∙ coeff (λ i → a (suc i)) ks

  coeff-cong : ∀ {a b : Layer n} → (∀ i → a i A.≈ b i) →
               ∀ ks → coeff a ks A.≈ coeff b ks
  coeff-cong e [] = A.refl
  coeff-cong e (k ∷ ks) =
    A.∙-cong (×-congʳ k (e zero)) (coeff-cong (λ i → e (suc i)) ks)

  neutral : ∀ k → k × A.ε A.≈ A.ε
  neutral 0 = A.refl
  neutral (ℕ.suc k) = A.trans (A.identityˡ _) (neutral k)

  idle : ∀ (ks : Vec ℕ n) → coeff (λ _ → A.ε) ks A.≈ A.ε
  idle [] = A.refl
  idle (k ∷ ks) = A.trans (A.∙-cong (neutral k) (idle ks)) (A.identityˡ _)

  fusion : ∀ (a b : Layer n) ks →
           coeff (λ i → a i A.∙ b i) ks A.≈ (coeff a ks A.∙ coeff b ks)
  fusion a b [] = A.sym (A.identityˡ _)
  fusion a b (k ∷ ks) = A.trans
    (A.∙-cong (×-distrib-+ (a zero) (b zero) k)
      (fusion (λ i → a (suc i)) (λ i → b (suc i)) ks))
    (medial _ _ _ _)

  vacuum : ∀ (a : Layer n) → coeff a (replicate n 0) A.≈ A.ε
  vacuum {0} a = A.refl
  vacuum {ℕ.suc n} a = A.trans (A.identityˡ _) (vacuum (λ i → a (suc i)))

  photon : Fin n → Vec ℕ n
  photon {ℕ.suc n} zero = 1 ∷ replicate n 0
  photon (suc i) = 0 ∷ photon i

  detect : ∀ (a : Layer n) i → coeff a (photon i) A.≈ a i
  detect a zero = A.trans
    (A.∙-cong (×-homo-1 (a zero)) (vacuum (λ i → a (suc i)))) (A.identityʳ _)
  detect a (suc i) = A.trans (A.identityˡ _) (detect (λ j → a (suc j)) i)

  module Modes (r : ℕ) where
    open W r using (_≈_ ; sum ; preserves ; normalize ; trans ; sym ; axiom ; rename)

    entry : Word (Layer r) → Vec ℕ r → A.Carrier
    entry ε       ks = A.ε
    entry [ a ]ʷ  ks = coeff a ks
    entry (u • v) ks = entry u ks A.∙ entry v ks

    accumulate : ∀ w ks → entry w ks A.≈ coeff (sum w) ks
    accumulate ε       ks = A.sym (idle ks)
    accumulate [ a ]ʷ  ks = A.refl
    accumulate (u • v) ks = A.trans (A.∙-cong (accumulate u ks) (accumulate v ks))
                                    (A.sym (fusion (sum u) (sum v) ks))

    soundness : ∀ {u v} → u ≈ v → ∀ ks → entry u ks A.≈ entry v ks
    soundness {u} {v} p ks = A.trans (accumulate u ks)
      (A.trans (coeff-cong (preserves p) ks) (A.sym (accumulate v ks)))

    -- One single-photon input per mode determines the entire word.
    recover : ∀ w i → entry w (photon i) A.≈ sum w i
    recover w i = A.trans (accumulate w (photon i)) (detect (sum w) i)

    single-photon : ∀ {u v} → (∀ i → entry u (photon i) A.≈ entry v (photon i)) → u ≈ v
    single-photon {u} {v} eq =
      trans (normalize u) (trans (axiom (rename same)) (sym (normalize v)))
      where
        same : ∀ i → sum u i A.≈ sum v i
        same i = A.trans (A.sym (recover u i)) (A.trans (eq i) (recover v i))

    completeness : ∀ {u v} → (∀ ks → entry u ks A.≈ entry v ks) → u ≈ v
    completeness {u} {v} eq = single-photon {u} {v} (λ i → eq (photon i))

-- A π shift in the first mode gives opposite signs at occupations
-- (1,1) and (2,1), even though both modes are occupied in both inputs.
module Parity where
  open Shifts (CommutativeRing.+-commutativeMonoid xor-∧-commutativeRing)
  first : Layer 2
  first zero = true
  first (suc _) = false

  odd : coeff first (1 ∷ 1 ∷ []) ≡ true
  odd = refl

  even : coeff first (2 ∷ 1 ∷ []) ≡ false
  even = refl
