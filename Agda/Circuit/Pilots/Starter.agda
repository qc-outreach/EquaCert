{-# OPTIONS --safe --cubical-compatible #-}

-- Copy one classical bit. Merging two copies succeeds only if they agree.
module Circuit.Pilots.Starter where

open import Data.Bool.Base using (false ; true)
open import Data.Maybe.Base using (just ; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using ([] ; _∷_)
import Relation.Binary.PropositionalEquality as E
import Circuit.Typed.Diagram
import Circuit.Semantics.Model
import Circuit.Typed.Ancilla as A
import Circuit.Semantics.Partial as P
open import Circuit.Parameterised.Substitution using (Sub ; apply ; module Translate)

-- 1. Gate m n has m inputs and n outputs. Run f ▷ g from left to right.
data Gate : ℕ → ℕ → Set where
  copy  : Gate 1 2
  merge : Gate 2 1

open Circuit.Typed.Diagram Gate

data Laws : Rule where
  round-trip : Laws (box copy ▷ box merge) id

open Theory Laws

-- 2. A partial Boolean map returns nothing when a test fails.
image : ∀ {m n} → Gate m n → P.B.Map m n
image copy  (b ∷ []) = just (b ∷ b ∷ [])
image merge (false ∷ false ∷ []) = just (false ∷ [])
image merge (true  ∷ true  ∷ []) = just (true ∷ [])
image merge (false ∷ true  ∷ []) = nothing
image merge (true  ∷ false ∷ []) = nothing

-- 3. Prove the axiom on both inputs. EquaCert lifts this to all proofs.
module I = Circuit.Semantics.Model.Interpret P.B.model Gate image

valid : I.Valid Laws
valid round-trip (false ∷ []) = E.refl
valid round-trip (true  ∷ []) = E.refl

sound : ∀ {m n} {f g : Circuit m n} → f ≈ g → f I.≃ g
sound = I.sound Laws valid

-- 4. Reuse the axiom in parallel on a register of two bits.
pair : Circuit 2 2
pair = (box copy ▷ box merge) ⊗ (box copy ▷ box merge)

simplify : pair ≈ id
simplify = trans (par (axiom round-trip) (axiom round-trip)) tensor-id

pair-ok : pair I.≃ id
pair-ok = sound simplify

-- 5. Optional. Translate each gate into a circuit with CNOT and a
-- scratch bit. A proof for each source axiom transfers every derivation.
expand : Sub Gate A.Gate
expand copy  = A.copy
expand merge = A.merge

module ToAncilla = Translate Laws A.R expand

preserve : ToAncilla.Valid
preserve round-trip = A.copy-merge

expanded-ok : apply expand pair P.I.≃ A.D.id
expanded-ok = P.I.sound A.R P.valid (ToAncilla.derive preserve simplify)

-- 6. Check that the expansion preserves the meaning of every circuit.
-- Translating a derivation alone would not establish this.
import Circuit.Semantics.Compilation
module Compiler = Circuit.Semantics.Compilation P.B.model image (λ g → A.run (A.D.box g)) expand

matches : Compiler.Correct
matches copy (false ∷ []) = E.refl
matches copy (true  ∷ []) = E.refl
matches merge (false ∷ false ∷ []) = E.refl
matches merge (false ∷ true  ∷ []) = E.refl
matches merge (true  ∷ false ∷ []) = E.refl
matches merge (true  ∷ true  ∷ []) = E.refl

agree : ∀ {m n} (f : Circuit m n) → I.eval f P.B.∼ P.I.eval (apply expand f)
agree = Compiler.agree matches
