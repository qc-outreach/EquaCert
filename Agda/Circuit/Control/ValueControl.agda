{-# OPTIONS --safe --cubical-compatible #-}

-- Value control on computational basis states in arbitrary dimension.
-- Use a predicate to make the same construction cover several values.
open import Data.Nat.Base using (ℕ ; suc)
open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Fin.Base using (Fin)
module Circuit.Control.ValueControl (d : ℕ) (enabled : Fin d → Bool) where

open import Data.Vec.Base using (_∷_)
open import Data.Maybe.Base using (map ; nothing ; just)
import Relation.Binary.PropositionalEquality as E
open import Circuit.Semantics.Partial using (module Maps)
open import Circuit.Control.Control using (Choice)
open Maps (Fin d)

mux : ∀ {n} → Map n n → Map n n → Map (suc n) (suc n)
mux f g (x ∷ xs) with enabled x
... | false = map (x ∷_) (f xs)
... | true  = map (x ∷_) (g xs)

respect : ∀ {n} {f f′ g g′ : Map n n} →
  f ∼ f′ → g ∼ g′ → mux f g ∼ mux f′ g′
respect p q (x ∷ xs) with enabled x
... | false = E.cong (map (x ∷_)) (p xs)
... | true  = E.cong (map (x ∷_)) (q xs)

idle : ∀ {n} → mux {n} just just ∼ just
idle (x ∷ xs) with enabled x
... | false = E.refl
... | true = E.refl

compose : ∀ {n} {f g h k : Map n n} →
  thenM (mux f g) (mux h k) ∼ mux (thenM f h) (thenM g k)
compose {f = f} {g} (x ∷ xs) with enabled x in fact
... | false with f xs
...   | nothing = E.refl
...   | just ys rewrite fact = E.refl
compose {f = f} {g} (x ∷ xs) | true with g xs
...   | nothing = E.refl
...   | just ys rewrite fact = E.refl

choice : Choice model
choice = record { choose = mux ; cong = respect ; idle = idle ; compose = compose }
