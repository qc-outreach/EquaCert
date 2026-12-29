{-# OPTIONS --safe --cubical-compatible #-}

-- Delorme, Figure 2 and Definition 3.9. Here the structural crossing
-- is primitive. Reversal of CX uses the crossing on both sides.
open import Algebra.Bundles using (Monoid ; CommutativeSemiring)
open import Level using (0ℓ)
module Circuit.Delorme.Original (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A)
  (S : CommutativeSemiring 0ℓ 0ℓ) where

open import Data.Nat.Base using (ℕ ; suc ; _+_)
open import Data.Nat.Properties using (+-comm ; +-assoc ; +-identityʳ)
open import Data.Product.Base using (_×_ ; _,_)
import Relation.Binary.PropositionalEquality as Eq
open import Circuit.Delorme.Language A neg half π renaming (phase to global)
import Circuit.Delorme.Circuit A neg half π S as Code
import Circuit.Delorme.Placement A neg half π S as Place
import Circuit.Delorme.Target A neg half π S as Target
import Circuit.Typed.Diagram
import Circuit.Typed.Words
open Code using (module C ; module Q)

data Alphabet : ℕ → ℕ → Set where
  baseGate : ∀ {m n} → Q.Gate m n → Alphabet m n
  crossing : Alphabet 2 2

module O = Circuit.Typed.Diagram Alphabet
open O using (id ; box ; _▷_ ; _⊗_)

End : ℕ → Set
End n = O.Circuit n n

embed : ∀ {i j} → C.Circuit i j → O.Circuit i j
embed C.id = id
embed (C.box g) = box (baseGate g)
embed (f C.▷ g) = embed f ▷ embed g
embed (f C.⊗ g) = embed f ⊗ embed g

τ = π +θ π
π/2 = half π
π/4 = half π/2
H = box (baseGate Q.H)
CX = box (baseGate Q.CX)
phase : Angle → End 1
phase a = box (baseGate (Q.P a))
scalar : Angle → End 0
scalar a = box (baseGate (Q.scalar a))
swap = box crossing
rev = swap ▷ CX ▷ swap

cross : ∀ m → End (suc m)
cross 0 = id
cross (suc m) = id {1} ⊗ cross m ▷ swap ⊗ id {m}

front back : ∀ n → End (suc (suc n))
front 0 = id
front (suc n) = id {1} ⊗ front n ▷ swap ⊗ id {suc n}
back 0 = id
back (suc n) = swap ⊗ id {suc n} ▷ id {1} ⊗ back n

reverse-CX : ∀ n → End (suc (suc n))
reverse-CX 0 = rev
reverse-CX (suc n) = id {1} ⊗ reverse-CX n

Hguard : ∀ n → End (suc (suc n))
Hguard n = embed (Place.Hguard n)
last : ∀ n → End (suc n)
last n = embed (Target.last n)
short : W → End 1
short w = embed (Code.short w)

pad : ∀ n → End (suc n) → End (suc (suc n))
pad n f = Eq.subst End (+-comm (suc n) 1) (f ⊗ id {1})

module Successor (n : ℕ) (lower : W → End (suc n)) where
  control-phase : Angle → End (suc (suc n))
  control-phase a = pad n (lower (Z a))

  placed : W → End (suc (suc n))
  placed w = front n ▷ id {1} ⊗ lower w ▷ back n

  rotation : Angle → End (suc (suc n))
  rotation a = placed (R (half a)) ▷ Hguard n ▷ reverse-CX n ▷
               placed (R (neg (half a))) ▷ reverse-CX n ▷ Hguard n

  gate : Gate → End (suc (suc n))
  gate (global a) = control-phase a
  gate (rx a) = rotation a
  gate (x a) = control-phase (half a) ▷ rotation a
  gate (z a) = control-phase (half a) ▷ last (suc n) ▷ rotation a ▷ last (suc n)

  module Words = Circuit.Typed.Words.Interpret Alphabet gate

ordered : ∀ n → W → End (suc n)
ordered 0 = short
ordered (suc n) = Successor.Words.read n (ordered n)

-- Only the coherence laws used by this proof are needed.
data Structural : O.Rule where
  left : ∀ {m} (f : End m) → Structural (id {0} ⊗ f) f
  right : ∀ {m} (f : End m) →
    Structural (Eq.subst End (+-identityʳ m) (f ⊗ id {0})) f
  regroup : ∀ {i j k} (f : End i) (g : End j) (h : End k) →
    Structural (Eq.subst End (+-assoc i j k) ((f ⊗ g) ⊗ h)) (f ⊗ g ⊗ h)
  involution : Structural (swap ▷ swap) id
  natural : ∀ {m} (f : End m) →
    Structural (Eq.subst End (+-comm m 1) (f ⊗ id {1}) ▷ cross m)
               (cross m ▷ id {1} ⊗ f)

module Theory (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where
  data Aᵤ : O.Rule where
    p : Aᵤ (scalar τ) id
    p+ : ∀ a b → Aᵤ (scalar a ▷ scalar b) (scalar (a +θ b))
    z-period : Aᵤ (phase τ) id
    hh : Aᵤ (H ▷ H) id
    h : Aᵤ H (short (zxz (neg π/4) π/2 π/2 π/2))
    e : ∀ a b c {s i j k} → Euler a b c Eq.≡ (s , i , j , k) →
        Aᵤ (short (X a • Z b • X c)) (short (zxz s i j k))
    bg : Aᵤ (CX ▷ rev) (swap ▷ CX)
    cx-phase : ∀ a → Aᵤ (CX ▷ phase a ⊗ id {1} ▷ CX) (phase a ⊗ id {1})
    cz : Aᵤ (id {1} ⊗ H ▷ CX ▷ id {1} ⊗ H)
            (phase π/2 ⊗ phase π/2 ▷ CX ▷ id {1} ⊗ phase (neg π/2) ▷ CX)
    zₙ : ∀ n → Aᵤ (ordered (suc (suc n)) (Z τ)) id

  data QC : O.Rule where
    wire : ∀ {m n} {f g : O.Circuit m n} → Structural f g → QC f g
    ax : ∀ {m n} {f g : O.Circuit m n} → Aᵤ f g → QC f g

  module T = O.Theory QC
