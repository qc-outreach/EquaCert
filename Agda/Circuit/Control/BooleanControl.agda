{-# OPTIONS --cubical-compatible --safe #-}

-- A Boolean control bit selects one partial map and survives success.
-- Failure in the unselected branch cannot abort the active branch.
module Circuit.Control.BooleanControl where

open import Data.Bool.Base using (false ; true)
open import Data.Nat.Base using (suc)
open import Data.Maybe.Base using (just ; nothing ; map)
open import Data.Vec.Base using ([] ; _∷_)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_ ; _≢_)
import Circuit.Typed.Ancilla as A
import Circuit.Semantics.Partial as P
open P.B

choose : ∀ {n} → Map n n → Map n n → Map (suc n) (suc n)
choose f g (false ∷ xs) = map (false ∷_) (f xs)
choose f g (true  ∷ xs) = map (true  ∷_) (g xs)

choose-cong : ∀ {n} {f f′ g g′ : Map n n} →
  f ∼ f′ → g ∼ g′ → choose f g ∼ choose f′ g′
choose-cong p q (false ∷ xs) = Eq.cong (map (false ∷_)) (p xs)
choose-cong p q (true  ∷ xs) = Eq.cong (map (true  ∷_)) (q xs)

idle : ∀ {n} → choose {n} just just ∼ just
idle (false ∷ xs) = Eq.refl
idle (true  ∷ xs) = Eq.refl

compose : ∀ {n} {f g h k : Map n n} →
  thenM (choose f g) (choose h k) ∼ choose (thenM f h) (thenM g k)
compose {f = f} (false ∷ xs) with f xs
... | nothing = Eq.refl
... | just ys = Eq.refl
compose {g = g} (true ∷ xs) with g xs
... | nothing = Eq.refl
... | just ys = Eq.refl

import Circuit.Control.Control as Control
open A.D using (_▷_)

choice : Control.Choice model
choice = record
  { choose = choose
  ; cong = choose-cong
  ; idle = idle
  ; compose = compose
  }

module L = Control.Extend A.Gate A.R
module S = L.Semantics model (λ g → A.run (A.D.box g)) P.valid choice

-- The body may temporarily change width, provided its boundary is square.
controlled-round-trip : L.control (A.copy ▷ A.merge) L.T.≈ L.C.id
controlled-round-trip = L.T.trans (L.control-cong A.copy-merge) L.control-id

round-trip : ∀ s → S.I.eval (L.control (A.copy ▷ A.merge)) s ≡ just s
round-trip = S.sound controlled-round-trip

test-equal : L.C.Circuit 3 3
test-equal = L.control (A.merge ▷ A.copy)

disabled : ∀ xs → S.I.eval test-equal (false ∷ xs) ≡ just (false ∷ xs)
disabled xs = Eq.refl

enabled : ∀ xs → S.I.eval test-equal (true ∷ xs) ≡
                 map (true ∷_) (A.run (A.merge ▷ A.copy) xs)
enabled xs = Eq.cong (map (true ∷_)) (P.agree (A.merge ▷ A.copy) xs)

enabled-reject : ∀ {x y} → x ≢ y → S.I.eval test-equal (true ∷ x ∷ y ∷ []) ≡ nothing
enabled-reject {x} {y} neq =
  Eq.trans (enabled (x ∷ y ∷ [])) (Eq.cong (map (true ∷_)) (A.reject neq))

enabled-accept : ∀ x → S.I.eval test-equal (true ∷ x ∷ x ∷ []) ≡ just (true ∷ x ∷ x ∷ [])
enabled-accept x =
  Eq.trans (enabled (x ∷ x ∷ [])) (Eq.cong (map (true ∷_)) (A.accept x))

-- Reuse the base proof of idempotence under a common control.
repeat-test : (test-equal L.C.▷ test-equal) L.T.≈ test-equal
repeat-test = L.T.trans (L.control-seq (A.merge ▷ A.copy) (A.merge ▷ A.copy))
                       (L.control-cong A.projector)
