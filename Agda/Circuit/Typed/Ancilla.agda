{-# OPTIONS --cubical-compatible --safe #-}

-- A partial Boolean map. Testing a wire for zero can fail, whereas
-- discarding a wire would succeed on every input.
module Circuit.Typed.Ancilla where

open import Data.Bool.Base using (Bool ; false ; true ; _xor_)
open import Data.Empty using (⊥-elim)
open import Data.Maybe.Base using (Maybe ; just ; nothing ; _>>=_ ; zipWith)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec ; [] ; _∷_ ; _++_ ; take ; drop)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_ ; _≢_)
import Circuit.Typed.Diagram

data Gate : ℕ → ℕ → Set where
  init : Gate 0 1
  test : Gate 1 0
  cx   : Gate 2 2

module D = Circuit.Typed.Diagram Gate
open D

wire : Circuit 1 1
wire = id

copy : Circuit 1 2
copy = (wire ⊗ box init) ▷ box cx

merge : Circuit 2 1
merge = box cx ▷ (wire ⊗ box test)

data R : Rule where
  cancel-CX : R (box cx ▷ box cx) id
  init-test : R (box init ▷ box test) id

open D.Theory R

-- Only two local axioms. The tensor laws lift the zero-wire identity
-- into the context of a live wire.
copy-merge : (copy ▷ merge) ≈ wire
copy-merge = trans assoc
  (trans (seq refl (sym assoc))
  (trans (seq refl (seq (axiom cancel-CX) refl))
  (trans (seq refl left-unit)
  (trans (sym interchange)
  (trans (par left-unit (axiom init-test)) tensor-id)))))

-- Equational idempotence follows already from copy-merge.
projector : ((merge ▷ copy) ▷ (merge ▷ copy)) ≈ (merge ▷ copy)
projector = trans assoc (seq refl (trans (sym assoc)
                     (trans (seq copy-merge refl) left-unit)))

Bits : ℕ → Set
Bits = Vec Bool

run : ∀ {m n} → Circuit m n → Bits m → Maybe (Bits n)
run id          s             = just s
run (box init)  []            = just (false ∷ [])
run (box test)  (false ∷ [])  = just []
run (box test)  (true  ∷ [])  = nothing
run (box cx)    (x ∷ y ∷ [])  = just (x ∷ (x xor y) ∷ [])
run (f ▷ g)     s             = run f s >>= run g
run (_⊗_ {m} f g) s           = zipWith _++_ (run f (take m s)) (run g (drop m s))

rule-sound : ∀ {m n} {f g : Circuit m n} → R f g → ∀ s → run f s ≡ run g s
rule-sound init-test [] = Eq.refl
rule-sound cancel-CX (false ∷ y ∷ []) = Eq.refl
rule-sound cancel-CX (true ∷ false ∷ []) = Eq.refl
rule-sound cancel-CX (true ∷ true ∷ []) = Eq.refl

round-trip : ∀ (s : Bits 1) → run (copy ▷ merge) s ≡ just s
round-trip (false ∷ []) = Eq.refl
round-trip (true  ∷ []) = Eq.refl

-- The opposite composite is the partial identity on the diagonal.
accept : ∀ b → run (merge ▷ copy) (b ∷ b ∷ []) ≡ just (b ∷ b ∷ [])
accept false = Eq.refl
accept true  = Eq.refl

reject : ∀ {x y} → x ≢ y → run (merge ▷ copy) (x ∷ y ∷ []) ≡ nothing
reject {false} {false} neq = ⊥-elim (neq Eq.refl)
reject {false} {true}  _   = Eq.refl
reject {true}  {false} _   = Eq.refl
reject {true}  {true}  neq = ⊥-elim (neq Eq.refl)
