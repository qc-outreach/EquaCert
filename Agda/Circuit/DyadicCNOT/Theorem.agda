{-# OPTIONS --safe --cubical-compatible #-}
-- Makary, Theorem 8.4. At precision κ = κ₀ + 2, false selects the
-- linear signature, true the affine signature. Words are in operator
-- order. The right operand acts first.
open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Theorem (κ₀ : ℕ) (aff : Bool) where

open import Circuit.DyadicCNOT.Syntactics κ₀ aff public
  using (Gate ; CNOT-gate ; SWAP-gate ; T-gate ; X-gate ; ω-gate ; level ; M ; power-two)
open import Circuit.Nary.Arity Gate public using (Placed ; Circuit ; place ; offset ; start ; shift)
open import Circuit.DyadicCNOT.Placement κ₀ aff public
  using (Original ; module Rules ; eval ; sound ; recover ; decode)
open Rules public using (_≈_ ; Law)
open import Circuit.DyadicCNOT.Semantics κ₀ public using (Bits ; Residue ; Op ; _≐_)
import Circuit.DyadicCNOT.Evaluation as Evaluation
import Circuit.DyadicCNOT.WithoutX as Linear
import Circuit.DyadicCNOT.WithX as Affine

private
  theorem : ∀ a n → Evaluation.Complete κ₀ a n
  theorem false = Linear.completeness κ₀
  theorem true  = Affine.completeness κ₀

complete : ∀ {n} {u v : Circuit n} → eval u ≐ eval v → u ≈ v
complete {n} {u} {v} e = recover (theorem aff n {decode u} {decode v} e)
