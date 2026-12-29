{-# OPTIONS --cubical-compatible --safe #-}

-- A drop-in alphabet for Word and Presentation. The arity k belongs to
-- the signature. The ambient width also includes the two idle margins.
open import Data.Nat.Base using (ℕ ; suc ; _+_)
module Circuit.Nary.Arity (Gate : ℕ → Set) where

open import Word.Base using (Word ; WRel ; [_]ʷ ; _•_ ; wmap)
import Circuit.Base Gate as Old
import Presentation.Base as P
import Presentation.Properties as PP

private variable
  k n : ℕ

data Placed : ℕ → Set where
  start : Gate k → (above : ℕ) → Placed (k + above)
  shift : Placed n → Placed (suc n)

Circuit : ℕ → Set
Circuit n = Word (Placed n)

offset : (below : ℕ) → Placed n → Placed (below + n)
offset 0       g = g
offset (suc b) g = shift (offset b g)

place : (below : ℕ) → Gate k → (above : ℕ) → Circuit (below + (k + above))
place b g a = [ offset b (start g a) ]ʷ

-- Old generators translate without changing any client's pattern matches.
includeGate : Old.Gen n → Placed n
includeGate {n} (Old.gate₀ g) = start g n
includeGate (Old.gate₁ {n} g) = start g n
includeGate (Old.gate₂ {n} g) = start g n
includeGate (Old.gate₃ {n} g) = start g n
includeGate (g Old.↥)         = shift (includeGate g)

includeWord : Old.Circuit n → Circuit n
includeWord = wmap includeGate

-- Like Circuit.Base, a rule at one width lifts by shifting. The user
-- specifies which rules also hold with extra idle wires above.
module Theory (R : ∀ n → WRel (Placed n)) where
  data Law : ∀ n → WRel (Placed n) where
    rule : ∀ {u v} → R n u v → Law n u v
    under : ∀ {u v} → Law n u v → Law (suc n) (wmap shift u) (wmap shift v)
    disjoint : (g : Gate (suc k)) (h : Placed n) →
      Law (suc k + n) ([ offset (suc k) h ]ʷ • [ start g n ]ʷ)
                       ([ start g n ]ʷ • [ offset (suc k) h ]ʷ)
    scalar : (s : Gate 0) →
      Law (suc n) [ shift (start s n) ]ʷ [ start s (suc n) ]ʷ

  infix 4 _≈_
  _≈_ : ∀ {n} → WRel (Placed n)
  _≈_ {n} = P._≈_ (Law n)

  lift : ∀ {u v : Circuit n} → u ≈ v → wmap shift u ≈ wmap shift v
  lift {n} = PP.GenCongruence.fʷ-cong (Law n) (Law (suc n)) shift
                                      (λ p → P.axiom (under p))
