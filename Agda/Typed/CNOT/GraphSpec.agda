{-# OPTIONS --safe #-}
-- Target: the affine-matrix graph construction in Cockett, Comfort and
-- Srinivasan, The Category CNOT, Lemma C.22, pp. 290–291.
-- https://arxiv.org/pdf/1707.02348#page=33
-- The printed type n → m does not retain the input. This specification
-- uses the graph <id,f> : n → n + m, including for non-injective f.
-- It does not assert fullness or categorical equivalence.
--
-- Acceptance tests take an implementation. Typed.CNOT.Graph supplies
-- the closed value solution and instantiates these tests. Check both
-- by running ./check Agda/Typed/AffineGraph.agda from the repository root.

module Typed.CNOT.GraphSpec where

open import Typed.CNOT.Source
import Typed.CNOT.Guards as G
open import Typed.CNOT.Faithful using (_≋_)
open import Typed.CNOT.Sound using (correct)
open import Data.Product.Base using (proj₁)
open import Data.Vec.Base using (_++_)
open import Relation.Binary.PropositionalEquality using (trans ; sym)

-- Row entries are the n coefficients in wire order, then the offset.
-- The output is a genuine source circuit, without free named controls.
record GraphCompiler : Set where
  constructor verified
  field
    graph : ∀ {n m} → Vec (A n) m → C.Circuit n (n + m)
    graph-ok : ∀ {n m} (r : Vec (A n) m) (x : Bits n) →
      eval (graph r) x ≡ just (x ++ G.values n r x)

-- Branch 12 already supplies the hard equality-to-derivation direction.
-- No additional rewrite rule is needed to compare two implementations.
unique : (p q : GraphCompiler) (r : Vec (A n) m) →
  lift 0 (GraphCompiler.graph p r) ≋ lift 0 (GraphCompiler.graph q r)
unique p q r = proj₁ (correct (GraphCompiler.graph p r) (GraphCompiler.graph q r))
  (λ x → trans (GraphCompiler.graph-ok p r x) (sym (GraphCompiler.graph-ok q r x)))

-- Matrix and shift on p. 291, with wires read from the top.
-- The matrix sends input c to the first new output. The drawing sends
-- c to the second. Follow the matrix in the acceptance check below.
example : Vec (A 3) 2
example = (true ∷ false ∷ true ∷ false ∷ []) ∷
          (true ∷ false ∷ false ∷ true ∷ []) ∷ []

drawing : Vec (A 3) 2
drawing = (true ∷ false ∷ false ∷ false ∷ []) ∷
          (true ∷ false ∷ true ∷ true ∷ []) ∷ []

input001 : Bits 3
input001 = false ∷ false ∷ true ∷ []

-- These two regression checks do not assume a compiler.
matrix-001 : G.values 3 example input001 ≡ true ∷ true ∷ []
matrix-001 = refl

drawing-001 : G.values 3 drawing input001 ≡ false ∷ false ∷ []
drawing-001 = refl

module Acceptance (solution : GraphCompiler) where
  open GraphCompiler solution

  -- A constant map out of the empty register.
  constant : eval (graph {0} ((false ∷ []) ∷ (true ∷ []) ∷ [])) []
             ≡ just (false ∷ true ∷ [])
  constant = graph-ok {0} ((false ∷ []) ∷ (true ∷ []) ∷ []) []

  -- No new outputs. The two input wires must still be present.
  no-rows : ∀ a b → eval (graph {2} []) (a ∷ b ∷ []) ≡ just (a ∷ b ∷ [])
  no-rows a b = graph-ok {2} [] (a ∷ b ∷ [])

  -- The parity alone loses information. The two graph values differ.
  parity : Vec (A 2) 1
  parity = (true ∷ true ∷ false ∷ []) ∷ []
  at-00 : eval (graph parity) (false ∷ false ∷ []) ≡ just (false ∷ false ∷ false ∷ [])
  at-00 = graph-ok parity (false ∷ false ∷ [])
  at-11 : eval (graph parity) (true ∷ true ∷ []) ≡ just (true ∷ true ∷ false ∷ [])
  at-11 = graph-ok parity (true ∷ true ∷ [])

  -- The displayed matrix with the original input retained.
  three-to-five : ∀ a b c → eval (graph example) (a ∷ b ∷ c ∷ []) ≡
                   just (a ∷ b ∷ c ∷ (a xor c) ∷ (a xor true) ∷ [])
  three-to-five a b false = graph-ok example (a ∷ b ∷ false ∷ [])
  three-to-five a b true  = graph-ok example (a ∷ b ∷ true ∷ [])
