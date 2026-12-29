{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (true)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Diagonal.Scalar (κ₀ : ℕ) where

open import Data.Nat.Base using (_%_) renaming (_+_ to _⊞_)
import Data.Nat.Properties as N
open import Data.Product.Base using (_×_ ; _,_ ; proj₂)
open import Data.Fin.Base using (toℕ)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_)
open import Word.Base using (_•_ ; _^_)
open import Circuit.DyadicCNOT.Semantics κ₀
open import Circuit.DyadicCNOT.AffineLetters κ₀
open import Circuit.DyadicCNOT.Interpretation κ₀ true using (⟦_⟧)
open import Circuit.DyadicCNOT.Reasoning κ₀ true
open import Circuit.DyadicCNOT.Evaluation κ₀ true using (cancelˡ-⟦⟧)
open import Circuit.DyadicCNOT.Soundness κ₀ true using (sound)
open import Circuit.DyadicCNOT.Linear.Semantics κ₀ true using (zeros)
open import Circuit.DyadicCNOT.Diagonal.Calculus κ₀ true
open import Circuit.DyadicCNOT.Diagonal.Raw κ₀ true using (At ; combine ; powAt)
open import Circuit.DyadicCNOT.Diagonal.Table κ₀ true using (odd ; table ; zero-odd ; read-prod)
open import Circuit.DyadicCNOT.Diagonal.Kernel κ₀ true using (diagonal-complete)
private variable n : ℕ

dpart : ℕ → PE n → Circuit n
dpart s pe = ω ^ s • prod pe

scalarAt : ∀ i (x : Bits n) → At x (ω ^ i) i
scalarAt i x = E.trans (powAt {x = x} {ω} {1} E.refl i) (E.cong (λ j → x , res j) (N.*-identityʳ i))

φₑ : ℕ × PE n → Bits n → Residue
φₑ (s , pe) x = res (s ⊞ odd (table pe) x)

DS-ₑ : ∀ p (x : Bits n) → ⟦ dpart (Data.Product.Base.proj₁ p) (proj₂ p) ⟧ x ≡ (x , φₑ p x)
DS-ₑ (s , pe) x = combine {a = ω ^ s} {prod pe} {s} {odd (table pe) x} (scalarAt s x) (read-prod pe x)

-- Read the scalar on the zero vector, on which every parity vanishes.
diag-complete : ∀ s t (pe qe : PE n) → ⟦ dpart s pe ⟧ ≐ ⟦ dpart t qe ⟧ →
                n ⊢ dpart s pe ≈ dpart t qe
diag-complete {n} s t pe qe p = cong sc (diagonal-complete pe qe
   (cancelˡ-⟦⟧ (ω ^ t) (prod pe) (prod qe)
      (≐-trans (sound (front (prod pe) (sym sc))) p)))
  where
  open Width n
  read : ∀ i (l : PE n) → ⟦ dpart i l ⟧ zeros ≡ (zeros , res i)
  read i l = E.trans (DS-ₑ (i , l) zeros) (E.cong (λ j → zeros , res j)
    (E.trans (E.cong (i ⊞_) (zero-odd (table l))) (N.+-identityʳ i)))
  eq : res s ≡ res t
  eq = E.cong proj₂ (E.trans (E.sym (read s pe)) (E.trans (p zeros) (read t qe)))
  mod-eq : s % M ≡ t % M
  mod-eq = E.trans (E.sym (val s)) (E.trans (E.cong toℕ eq) (val t))
  sc : ω ^ s ≈ ω ^ t
  sc = trans (ωᵏ-mod s) (trans (refl' (E.cong (ω ^_) mod-eq)) (sym (ωᵏ-mod t)))
