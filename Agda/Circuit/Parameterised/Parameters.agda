{-# OPTIONS --cubical-compatible --safe #-}

-- A schema with independent parameters for the wire count and angles.
-- Treat angles as expressions until a valuation is supplied.
module Circuit.Parameterised.Parameters where

open import Data.Nat.Base using (ℕ ; suc)
import Circuit.Typed.Diagram as D
open import Circuit.Parameterised.Substitution using (Sub ; apply ; module Translate)

data Expr (V : Set) : Set where
  var : V → Expr V
  zero : Expr V
  plus : Expr V → Expr V → Expr V

data Gate (A : Set) : ℕ → ℕ → Set where
  phase : A → Gate A 1 1

module Language (A : Set) (z : A) (add : A → A → A) where
  open D (Gate A) public
  P : A → Circuit 1 1
  P a = box (phase a)

  data Laws : Rule where
    unit : Laws (P z) id
    fuse : ∀ a b → Laws (P a ▷ P b) (P (add a b))

  open Theory Laws public

  layer : (n : ℕ) → A → Circuit n n
  layer 0 a = id {0}
  layer (suc n) a = P a ⊗ layer n a

  fusion : ∀ n a b → layer n a ▷ layer n b ≈ layer n (add a b)
  fusion 0 a b = left-unit
  fusion (suc n) a b = trans (sym interchange) (par (axiom (fuse a b)) (fusion n a b))

module Instantiate {V A : Set} (z : A) (add : A → A → A) (ρ : V → A) where
  module S = Language (Expr V) zero plus
  module T = Language A z add

  eval : Expr V → A
  eval (var x) = ρ x
  eval zero = z
  eval (plus x y) = add (eval x) (eval y)

  σ : Sub (Gate (Expr V)) (Gate A)
  σ (phase x) = T.P (eval x)

  module Tr = Translate S.Laws T.Laws σ
  valid : Tr.Valid
  valid S.unit = T.axiom T.unit
  valid (S.fuse a b) = T.axiom (T.fuse (eval a) (eval b))

  specialize : ∀ {m n} {f g : S.Circuit m n} → f S.≈ g → apply σ f T.≈ apply σ g
  specialize = Tr.derive valid

-- Reuse the complete one-wire word presentation for a discrete instance.
-- The diagrammatic language may also express tensors, which are outside
-- the domain of the word theorem.
module HalfTurns where
  open import Data.Bool.Base using (Bool ; false ; _xor_)
  import Circuit.Parameterised.PhaseWords as PW
  import Circuit.Typed.Words
  import Relation.Binary.PropositionalEquality as E
  module A = Language Bool false _xor_
  module W = PW.HalfTurns
  module Read = Circuit.Typed.Words.Interpret (Gate Bool) A.P
  module Transfer = Read.Transfer W.Rule A.Laws

  preserve : ∀ {u v} → W.Rule u v → Read.read u A.≈ Read.read v
  preserve W.zero-phase = A.axiom A.unit
  preserve (W.fusion x y) = A.axiom (A.fuse x y)
  preserve (W.rename E.refl) = A.refl

  complete-words : ∀ {u v} → (∀ b a → W.run u b a E.≡ W.run v b a)
                 → Read.read u A.≈ Read.read v
  complete-words {u} {v} eq = Transfer.derive preserve (W.complete {u} {v} eq)
