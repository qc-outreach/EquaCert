{-# OPTIONS --safe --cubical-compatible #-}

-- Concrete expansion into scalar, H, P and adjacent CX gates.
-- Width n+1 has n positive controls at the front and one target at the end.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Circuit (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Circuit.Delorme.Language A neg half π
open import Circuit.Delorme.Expand A neg half π using (expand)
import Circuit.Delorme.Bridge A neg half π as Bridge
open import Data.Nat.Base using (ℕ ; suc)
open import Data.Nat.Properties using (+-comm)
open import Relation.Binary.PropositionalEquality using (_≡_ ; refl ; subst)
import Circuit.Pilots.Qubit
import Circuit.Typed.Diagram
import Circuit.Typed.Words

module Q = Circuit.Pilots.Qubit S A
module C = Circuit.Typed.Diagram Q.Gate
open C using (id ; box ; _⊗_ ; _▷_)

End : ℕ → Set
End n = C.Circuit n n

atom : Gate → End 1
atom (phase a) = box (Q.scalar a) ⊗ id {1}
atom (z a) = box (Q.P a)
atom (x a) = box Q.H ▷ box (Q.P a) ▷ box Q.H
atom (rx a) = atom (phase (neg (half a))) ▷ atom (x a)

short : W → End 1
short = Circuit.Typed.Words.Interpret.read Q.Gate atom

-- Keep the final target idle while computing a phase on the control register.
pad : ∀ n → End (suc n) → End (suc (suc n))
pad n f = subst End (+-comm (suc n) 1) (f ⊗ id {1})

-- XOR the parity of all preceding wires into the last wire. Undoing
-- the first CX restores the second wire, even when it started as 1.
ladder : ∀ n → End (suc (suc n))
ladder 0 = box Q.CX
ladder (suc n) = first ▷ id {1} ⊗ ladder n ▷ first
  where
  first = box Q.CX ⊗ id {suc n}

-- Cancel the suffix parity to retain only the first control. Two ladders
-- use 4n adjacent CX gates for n > 0, with no ancillas or swaps.
cx : ∀ n → End (suc (suc n))
cx 0 = box Q.CX
cx (suc n) = ladder (suc n) ▷ id {1} ⊗ ladder n

-- Decoding the expansion adds the new control as the first wire.
compile : ∀ n → W → End (suc n)
compile 0 = short
compile (suc n) = λ u → Bridge.Decode.read Q.Gate n
  (compile n) (cx n) (λ a → pad n (compile n (Z a))) (expand u)

guardZ : ∀ n → Angle → End (suc (suc n))
guardZ n a = pad n (compile n (Z a))

step : ∀ (Rules : C.Rule) n u → compile (suc n) u ≡
       Bridge.Interpret.read Q.Gate Rules n (compile n) (cx n) (guardZ n) (expand u)
step Rules n u = refl

unit : ∀ n → compile n ε ≡ id
unit 0 = refl
unit (suc n) = refl

seq : ∀ n a b → compile n (a • b) ≡ compile n a ▷ compile n b
seq 0 a b = refl
seq (suc n) a b = refl
