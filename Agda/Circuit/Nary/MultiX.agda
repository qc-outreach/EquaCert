{-# OPTIONS --cubical-compatible --safe #-}

-- One chosen target and n fixed positive controls, including n = 0.
-- Reuse the bit-flip presentation once for every arity. This does not
-- claim completeness when successive gates can choose different targets.
module Circuit.Nary.MultiX where

open import Data.Bool.Base using (Bool ; false ; true ; if_then_else_)
open import Data.Nat.Base using (ℕ ; zero ; suc)
open import Data.Vec.Base using (Vec ; [] ; _∷_ ; head ; replicate)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_)
open import Word.Base using (Word ; _•_ ; ε)
import Examples.BitFlip as Bit
open import Presentation.Base Bit.Rule using (_≈_ ; axiom)

private
  variable
    n : ℕ
    u v : Word Bit.Gate

enabled : Vec Bool n → Bool
enabled []           = true
enabled (false ∷ cs) = false
enabled (true  ∷ cs) = enabled cs

-- The first wire is the target. An inactive bank of controls leaves
-- every word unchanged on the entire register.
run : Word Bit.Gate → Vec Bool (suc n) → Vec Bool (suc n)
run w (b ∷ cs) = (if enabled cs then Bit.⟦ w ⟧ b else b) ∷ cs

mcx : Vec Bool (suc n) → Vec Bool (suc n)
mcx = run Bit.X

run-unit : (s : Vec Bool (suc n)) → run ε s ≡ s
run-unit (b ∷ cs) with enabled cs
... | true  = Eq.refl
... | false = Eq.refl

run-seq : ∀ u v (s : Vec Bool (suc n)) → run (u • v) s ≡ run v (run u s)
run-seq u v (b ∷ cs) with enabled cs
... | true  = Eq.refl
... | false = Eq.refl

sound : u ≈ v → ∀ (s : Vec Bool (suc n)) → run u s ≡ run v s
sound p (b ∷ cs) with enabled cs
... | true  = Eq.cong (_∷ cs) (Bit.sound p b)
... | false = Eq.refl

involutive : (s : Vec Bool (suc n)) → mcx (mcx s) ≡ s
involutive s = Eq.trans (Eq.sym (run-seq Bit.X Bit.X s))
                        (Eq.trans (sound (axiom Bit.cancel) s) (run-unit s))

-- Setting every control to true recovers the original semantics.
all-on : ∀ n → enabled (replicate n true) ≡ true
all-on zero    = Eq.refl
all-on (suc n) = all-on n

recover : ∀ n w b → head (run w (b ∷ replicate n true)) ≡ Bit.⟦ w ⟧ b
recover n w b rewrite all-on n = Eq.refl

complete : ∀ n → (∀ (s : Vec Bool (suc n)) → run u s ≡ run v s) → u ≈ v
complete {u} {v} n equal = Bit.complete λ b →
  Eq.trans (Eq.sym (recover n u b))
           (Eq.trans (Eq.cong head (equal (b ∷ replicate n true))) (recover n v b))

-- Place the same generator on any contiguous block. A proof for words
-- gives a derivation on a wider circuit with arbitrary idle margins.
open import Data.Nat.Base using (_+_)
open import Word.Base using (WRel ; wmap ; [_]ʷ)
import Circuit.Nary.Arity
import Presentation.Base as P
import Presentation.Properties as PP

data Gate : ℕ → Set where
  X : (controls : ℕ) → Gate (suc controls)

module A = Circuit.Nary.Arity Gate

at : (b c a : ℕ) → Bit.Gate → A.Placed (b + (suc c + a))
at b c a Bit.flip = A.offset b (A.start (X c) a)

data Rule : ∀ n → WRel (A.Placed n) where
  cancel : ∀ b c a → let x = [ at b c a Bit.flip ]ʷ in
    Rule _ (x • x) ε

module T = A.Theory Rule

place-complete : ∀ b c a → (∀ (s : Vec Bool (suc c)) → run u s ≡ run v s)
  → wmap (at b c a) u T.≈ wmap (at b c a) v
place-complete {u} {v} b c a eq =
  PP.GenCongruence.fʷ-cong Bit.Rule (T.Law _) (at b c a)
    (λ { Bit.cancel → P.axiom (T.rule (cancel b c a)) }) (complete {u} {v} c eq)

-- A four-wire gate commutes past a disjoint five-wire gate.
commute : let x = A.place 0 (X 3) 5
              y = A.place 4 (X 4) 0
          in y • x T.≈ x • y
commute = P.axiom (T.disjoint (X 3) (A.start (X 4) 0))
