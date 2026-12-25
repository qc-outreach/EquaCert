{-# OPTIONS --safe #-}
-- The Category CNOT, Inv.2 (Lemma B.14), in branch 12's calculus.
-- A second application characterises reversal of the affine graph circuit.
module Typed.GraphInverse where

open import Typed.CNOT.Source
open import Typed.CNOT.Dagger public
open import Typed.CNOT.Faithful using (_≋_)
open import Typed.CNOT.Sound using (correct)
open import Typed.AffineGraph using (graph ; graph-ok ; module Checks)
import Typed.CNOT.Guards as G
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (proj₁ ; proj₂)
open import Data.Vec.Base using (_++_)
open import Data.Vec.Properties using (++-injective)
open import Relation.Binary.PropositionalEquality using (_≢_ ; sym ; trans)
open C using (Circuit ; id ; _▷_)

-- Recovering a preimage on either side suffices.
private
  reverse-equal : (U V : Circuit n m) → U ≃ V → dagger U ≃ dagger V
  reverse-equal U V eq y with eval (dagger U) y in p | eval (dagger V) y in q
  ... | nothing | nothing = refl
  ... | just x | _ = trans (sym (reverse-ok V x y (trans (sym (eq x)) (forward-ok U x y p)))) q
  ... | nothing | just x =
    trans (sym p) (reverse-ok U x y (trans (eq x) (forward-ok V x y q)))

dagger-cong : (U V : Circuit n m) → lift 0 U ≋ lift 0 V →
              lift 0 (dagger U) ≋ lift 0 (dagger V)
dagger-cong U V p =
  proj₁ (correct (dagger U) (dagger V)) (reverse-equal U V (proj₂ (correct U V) p))

-- On failure both sides fail. On success the reverse circuit
-- recovers the input, so the final run reproduces the same output.
inv₂ : (U : Circuit n m) → lift 0 (U ▷ dagger U ▷ U) ≋ lift 0 U
inv₂ U = proj₁ (correct (U ▷ dagger U ▷ U) U) agree
  where
    agree : (U ▷ dagger U ▷ U) ≃ U
    agree x with eval U x in p
    ... | nothing = refl
    ... | just y rewrite reverse-ok U x y p = p

-- The graph is total, hence its forward-then-backward composite
-- equals the identity on every input, even if the matrix has a kernel.
recover-input : ∀ {n m} (rs : Vec (A n) m) (x : Bits n) →
  eval (dagger (graph rs)) (x ++ G.values n rs x) ≡ just x
recover-input rs x = reverse-ok (graph rs) x _ (graph-ok rs x)

left-inverse : ∀ {n m} (rs : Vec (A n) m) →
  lift 0 (graph rs ▷ dagger (graph rs)) ≋ lift 0 (id {n})
left-inverse rs = proj₁ (correct (graph rs ▷ dagger (graph rs)) id) agree
  where
    agree : (graph rs ▷ dagger (graph rs)) ≃ id
    agree x rewrite graph-ok rs x = recover-input rs x

-- Every successful backward run forces both the retained input
-- and the supplied outputs. No unrestricted right inverse is claimed.
only-on-graph : ∀ {n m} (rs : Vec (A n) m) (x : Bits n) (y : Bits m) (z : Bits n) →
  eval (dagger (graph rs)) (x ++ y) ≡ just z →
  (x ≡ z) × (y ≡ G.values n rs x)
only-on-graph rs x y z p with ++-injective x z
  (choose (trans (sym (forward-ok (graph rs) z (x ++ y) p)) (graph-ok rs z)))
... | refl , eq = refl , eq

reject : ∀ {n m} (rs : Vec (A n) m) (x : Bits n) (y : Bits m) →
  y ≢ G.values n rs x → eval (dagger (graph rs)) (x ++ y) ≡ nothing
reject rs x y bad with eval (dagger (graph rs)) (x ++ y) in p
... | nothing = refl
... | just z = ⊥-elim (bad (proj₂ (only-on-graph rs x y z p)))

-- Direct evaluations independently exercise the gate order and tests.
module Regression where
  open Checks using (parity)
  wrong-bit : eval (dagger (graph parity)) (false ∷ false ∷ true ∷ []) ≡ nothing
  wrong-bit = refl

  valid-pair : eval (dagger (graph parity)) (true ∷ true ∷ false ∷ []) ≡ just (true ∷ true ∷ [])
  valid-pair = refl

  empty : eval (dagger (graph {0} [])) [] ≡ just []
  empty = refl
