{-# OPTIONS --safe #-}
open import Typed.CNOT.Routing
module Typed.CNOT.Check {n : ℕ} (zs : Bits n) where

open W n
import Typed.Model as M₀
import Typed.CNOT.Evaluate as Symbolic
import Relation.Binary.PropositionalEquality as E

pick = Symbolic.lookup n zs

interpret : Gate n i j → B.Map i j
interpret start [] = just (true ∷ [])
interpret end (true ∷ []) = just []
interpret end (false ∷ []) = nothing
interpret cn (v ∷ r ∷ []) = just (v ∷ (r xor v) ∷ [])
interpret (read i) (v ∷ []) = just ((v xor pick i) ∷ [])
interpret (exchange i j) v = block i j v
interpret (route a b c d) v = switch a b c d v
module I = M₀.Interpret B.model (Gate n) interpret
open I using (eval)

g₁ : ∀ i (o : Maybe (Bits (i + i))) → gather 0 i (just []) o ≡ o
g₁ i nothing = E.refl
g₁ i (just y) = cong just (B.reassemble i i y)

du : ∀ (H : Circuit 1 2) i j (x : Bits i) (y : Bits j) →
   eval (dup H (i + j)) (x ++ y) ≡ gather i j (eval (dup H i) x) (eval (dup H j) y)
du H zero j [] y = E.sym (g₁ j (eval (dup H j) y))
du H (suc i) j (t′ ∷ x) y = E.trans
    (cong (gather 1 (i + j) (eval H (t′ ∷ []))) (du H i j x y))
    (g-cons i j (eval H (t′ ∷ [])) (eval (dup H i) x) (eval (dup H j) y))

dup-s : ∀ (H : Circuit 1 2) i (ys : Bits i) →
     (eval (dup H i) ys >>= block i i) ≡ eval (dup (H ▷ s) i) ys
dup-s H zero [] = E.refl
dup-s H (suc i) (t′ ∷ x) =
    E.trans (flip-gather i (eval H (t′ ∷ [])) (eval (dup H i) x))
      (cong₂ (gather 1 i) (flip-one (eval H (t′ ∷ []))) (dup-s H i x))
  where
    flip-one : (u : Maybe (Bits 2)) → (u >>= block 1 1) ≡ (u >>= eval s)
    flip-one nothing = E.refl
    flip-one (just (a ∷ b ∷ [])) = E.refl

valid : I.Valid Rule₀
valid one (false ∷ false ∷ []) = E.refl
valid one (false ∷ true ∷ []) = E.refl
valid one (true ∷ false ∷ []) = E.refl
valid one (true ∷ true ∷ []) = E.refl
valid two (false ∷ false ∷ []) = E.refl
valid two (false ∷ true ∷ []) = E.refl
valid two (true ∷ false ∷ []) = E.refl
valid two (true ∷ true ∷ []) = E.refl
valid three (false ∷ false ∷ false ∷ []) = E.refl
valid three (false ∷ false ∷ true ∷ []) = E.refl
valid three (false ∷ true ∷ false ∷ []) = E.refl
valid three (false ∷ true ∷ true ∷ []) = E.refl
valid three (true ∷ false ∷ false ∷ []) = E.refl
valid three (true ∷ false ∷ true ∷ []) = E.refl
valid three (true ∷ true ∷ false ∷ []) = E.refl
valid three (true ∷ true ∷ true ∷ []) = E.refl
valid fourP (false ∷ []) = E.refl
valid fourP (true ∷ []) = E.refl
valid fourT (false ∷ false ∷ []) = E.refl
valid fourT (false ∷ true ∷ []) = E.refl
valid fourT (true ∷ false ∷ []) = E.refl
valid fourT (true ∷ true ∷ []) = E.refl
valid five (false ∷ false ∷ false ∷ []) = E.refl
valid five (false ∷ false ∷ true ∷ []) = E.refl
valid five (false ∷ true ∷ false ∷ []) = E.refl
valid five (false ∷ true ∷ true ∷ []) = E.refl
valid five (true ∷ false ∷ false ∷ []) = E.refl
valid five (true ∷ false ∷ true ∷ []) = E.refl
valid five (true ∷ true ∷ false ∷ []) = E.refl
valid five (true ∷ true ∷ true ∷ []) = E.refl
valid six [] = E.refl
valid sevenP (false ∷ []) = E.refl
valid sevenP (true ∷ []) = E.refl
valid sevenT (false ∷ false ∷ []) = E.refl
valid sevenT (false ∷ true ∷ []) = E.refl
valid sevenT (true ∷ false ∷ []) = E.refl
valid sevenT (true ∷ true ∷ []) = E.refl
valid eight (false ∷ false ∷ false ∷ []) = E.refl
valid eight (false ∷ false ∷ true ∷ []) = E.refl
valid eight (false ∷ true ∷ false ∷ []) = E.refl
valid eight (false ∷ true ∷ true ∷ []) = E.refl
valid eight (true ∷ false ∷ false ∷ []) = E.refl
valid eight (true ∷ false ∷ true ∷ []) = E.refl
valid eight (true ∷ true ∷ false ∷ []) = E.refl
valid eight (true ∷ true ∷ true ∷ []) = E.refl
valid nine (false ∷ []) = E.refl
valid nine (true ∷ []) = E.refl
valid a-f (false ∷ false ∷ false ∷ false ∷ []) = E.refl
valid a-f (false ∷ false ∷ false ∷ true ∷ []) = E.refl
valid a-f (false ∷ false ∷ true ∷ false ∷ []) = E.refl
valid a-f (false ∷ false ∷ true ∷ true ∷ []) = E.refl
valid a-f (false ∷ true ∷ false ∷ false ∷ []) = E.refl
valid a-f (false ∷ true ∷ false ∷ true ∷ []) = E.refl
valid a-f (false ∷ true ∷ true ∷ false ∷ []) = E.refl
valid a-f (false ∷ true ∷ true ∷ true ∷ []) = E.refl
valid a-f (true ∷ false ∷ false ∷ false ∷ []) = E.refl
valid a-f (true ∷ false ∷ false ∷ true ∷ []) = E.refl
valid a-f (true ∷ false ∷ true ∷ false ∷ []) = E.refl
valid a-f (true ∷ false ∷ true ∷ true ∷ []) = E.refl
valid a-f (true ∷ true ∷ false ∷ false ∷ []) = E.refl
valid a-f (true ∷ true ∷ false ∷ true ∷ []) = E.refl
valid a-f (true ∷ true ∷ true ∷ false ∷ []) = E.refl
valid a-f (true ∷ true ∷ true ∷ true ∷ []) = E.refl
valid a-g (false ∷ false ∷ false ∷ false ∷ []) = E.refl
valid a-g (false ∷ false ∷ false ∷ true ∷ []) = E.refl
valid a-g (false ∷ false ∷ true ∷ false ∷ []) = E.refl
valid a-g (false ∷ false ∷ true ∷ true ∷ []) = E.refl
valid a-g (false ∷ true ∷ false ∷ false ∷ []) = E.refl
valid a-g (false ∷ true ∷ false ∷ true ∷ []) = E.refl
valid a-g (false ∷ true ∷ true ∷ false ∷ []) = E.refl
valid a-g (false ∷ true ∷ true ∷ true ∷ []) = E.refl
valid a-g (true ∷ false ∷ false ∷ false ∷ []) = E.refl
valid a-g (true ∷ false ∷ false ∷ true ∷ []) = E.refl
valid a-g (true ∷ false ∷ true ∷ false ∷ []) = E.refl
valid a-g (true ∷ false ∷ true ∷ true ∷ []) = E.refl
valid a-g (true ∷ true ∷ false ∷ false ∷ []) = E.refl
valid a-g (true ∷ true ∷ false ∷ true ∷ []) = E.refl
valid a-g (true ∷ true ∷ true ∷ false ∷ []) = E.refl
valid a-g (true ∷ true ∷ true ∷ true ∷ []) = E.refl
valid b-f (false ∷ false ∷ false ∷ false ∷ []) = E.refl
valid b-f (false ∷ false ∷ false ∷ true ∷ []) = E.refl
valid b-f (false ∷ false ∷ true ∷ false ∷ []) = E.refl
valid b-f (false ∷ false ∷ true ∷ true ∷ []) = E.refl
valid b-f (false ∷ true ∷ false ∷ false ∷ []) = E.refl
valid b-f (false ∷ true ∷ false ∷ true ∷ []) = E.refl
valid b-f (false ∷ true ∷ true ∷ false ∷ []) = E.refl
valid b-f (false ∷ true ∷ true ∷ true ∷ []) = E.refl
valid b-f (true ∷ false ∷ false ∷ false ∷ []) = E.refl
valid b-f (true ∷ false ∷ false ∷ true ∷ []) = E.refl
valid b-f (true ∷ false ∷ true ∷ false ∷ []) = E.refl
valid b-f (true ∷ false ∷ true ∷ true ∷ []) = E.refl
valid b-f (true ∷ true ∷ false ∷ false ∷ []) = E.refl
valid b-f (true ∷ true ∷ false ∷ true ∷ []) = E.refl
valid b-f (true ∷ true ∷ true ∷ false ∷ []) = E.refl
valid b-f (true ∷ true ∷ true ∷ true ∷ []) = E.refl
valid b-g (false ∷ false ∷ false ∷ false ∷ []) = E.refl
valid b-g (false ∷ false ∷ false ∷ true ∷ []) = E.refl
valid b-g (false ∷ false ∷ true ∷ false ∷ []) = E.refl
valid b-g (false ∷ false ∷ true ∷ true ∷ []) = E.refl
valid b-g (false ∷ true ∷ false ∷ false ∷ []) = E.refl
valid b-g (false ∷ true ∷ false ∷ true ∷ []) = E.refl
valid b-g (false ∷ true ∷ true ∷ false ∷ []) = E.refl
valid b-g (false ∷ true ∷ true ∷ true ∷ []) = E.refl
valid b-g (true ∷ false ∷ false ∷ false ∷ []) = E.refl
valid b-g (true ∷ false ∷ false ∷ true ∷ []) = E.refl
valid b-g (true ∷ false ∷ true ∷ false ∷ []) = E.refl
valid b-g (true ∷ false ∷ true ∷ true ∷ []) = E.refl
valid b-g (true ∷ true ∷ false ∷ false ∷ []) = E.refl
valid b-g (true ∷ true ∷ false ∷ true ∷ []) = E.refl
valid b-g (true ∷ true ∷ true ∷ false ∷ []) = E.refl
valid b-g (true ∷ true ∷ true ∷ true ∷ []) = E.refl
valid q-g (false ∷ false ∷ false ∷ false ∷ []) = E.refl
valid q-g (false ∷ false ∷ false ∷ true ∷ []) = E.refl
valid q-g (false ∷ false ∷ true ∷ false ∷ []) = E.refl
valid q-g (false ∷ false ∷ true ∷ true ∷ []) = E.refl
valid q-g (false ∷ true ∷ false ∷ false ∷ []) = E.refl
valid q-g (false ∷ true ∷ false ∷ true ∷ []) = E.refl
valid q-g (false ∷ true ∷ true ∷ false ∷ []) = E.refl
valid q-g (false ∷ true ∷ true ∷ true ∷ []) = E.refl
valid q-g (true ∷ false ∷ false ∷ false ∷ []) = E.refl
valid q-g (true ∷ false ∷ false ∷ true ∷ []) = E.refl
valid q-g (true ∷ false ∷ true ∷ false ∷ []) = E.refl
valid q-g (true ∷ false ∷ true ∷ true ∷ []) = E.refl
valid q-g (true ∷ true ∷ false ∷ false ∷ []) = E.refl
valid q-g (true ∷ true ∷ false ∷ true ∷ []) = E.refl
valid q-g (true ∷ true ∷ true ∷ false ∷ []) = E.refl
valid q-g (true ∷ true ∷ true ∷ true ∷ []) = E.refl
valid f-q (false ∷ false ∷ false ∷ false ∷ []) = E.refl
valid f-q (false ∷ false ∷ false ∷ true ∷ []) = E.refl
valid f-q (false ∷ false ∷ true ∷ false ∷ []) = E.refl
valid f-q (false ∷ false ∷ true ∷ true ∷ []) = E.refl
valid f-q (false ∷ true ∷ false ∷ false ∷ []) = E.refl
valid f-q (false ∷ true ∷ false ∷ true ∷ []) = E.refl
valid f-q (false ∷ true ∷ true ∷ false ∷ []) = E.refl
valid f-q (false ∷ true ∷ true ∷ true ∷ []) = E.refl
valid f-q (true ∷ false ∷ false ∷ false ∷ []) = E.refl
valid f-q (true ∷ false ∷ false ∷ true ∷ []) = E.refl
valid f-q (true ∷ false ∷ true ∷ false ∷ []) = E.refl
valid f-q (true ∷ false ∷ true ∷ true ∷ []) = E.refl
valid f-q (true ∷ true ∷ false ∷ false ∷ []) = E.refl
valid f-q (true ∷ true ∷ false ∷ true ∷ []) = E.refl
valid f-q (true ∷ true ∷ true ∷ false ∷ []) = E.refl
valid f-q (true ∷ true ∷ true ∷ true ∷ []) = E.refl
valid (twoR i) (false ∷ []) with pick i
... | true = E.refl
... | false = E.refl
valid (twoR i) (true ∷ []) with pick i
... | true = E.refl
... | false = E.refl
valid (fiveR i j) (false ∷ []) with pick i | pick j
... | false | false = E.refl
... | false | true = E.refl
... | true | false = E.refl
... | true | true = E.refl
valid (fiveR i j) (true ∷ []) with pick i | pick j
... | false | false = E.refl
... | false | true = E.refl
... | true | false = E.refl
... | true | true = E.refl
valid (fiveC i) (false ∷ false ∷ []) with pick i
... | false = E.refl
... | true = E.refl
valid (fiveC i) (false ∷ true ∷ []) with pick i
... | false = E.refl
... | true = E.refl
valid (fiveC i) (true ∷ false ∷ []) with pick i
... | false = E.refl
... | true = E.refl
valid (fiveC i) (true ∷ true ∷ []) with pick i
... | false = E.refl
... | true = E.refl
valid (eightR i) (false ∷ false ∷ []) with pick i
... | false = E.refl
... | true = E.refl
valid (eightR i) (false ∷ true ∷ []) with pick i
... | false = E.refl
... | true = E.refl
valid (eightR i) (true ∷ false ∷ []) with pick i
... | false = E.refl
... | true = E.refl
valid (eightR i) (true ∷ true ∷ []) with pick i
... | false = E.refl
... | true = E.refl
valid (left {v = v}) y with eval v y
... | just _ = E.refl
... | nothing = E.refl
valid (right₂ {v}) (a ∷ b ∷ []) with eval v (a ∷ b ∷ [])
... | just (c ∷ d ∷ []) = E.refl
... | nothing = E.refl
valid (right {v}) (a ∷ []) with eval v (a ∷ [])
... | just (c ∷ []) = E.refl
... | nothing = E.refl
valid (s₀ {v}) [] with eval v []
... | just [] = E.refl
... | nothing = E.refl
valid (shift {i = i} {v = v} {F} {G′}) y with eval v [] | eval F (take i y) | eval G′ (drop i y)
... | just [] | just _ | just _ = E.refl
... | just [] | just _ | nothing = E.refl
... | just [] | nothing | _ = E.refl
... | nothing | just _ | _ = E.refl
... | nothing | nothing | _ = E.refl
valid (sc {v} {w}) [] with eval v [] | eval w []
... | just [] | just [] = E.refl
... | nothing | just [] = E.refl
... | just [] | nothing = E.refl
... | nothing | nothing = E.refl
valid (assoc₀ {i = i} {v = v} {y} {r}) xs with eval v ([]) | eval y (take i xs) | eval r (drop i xs)
... | just ([]) | just _ | just _ = E.refl
... | just ([]) | just _ | nothing = E.refl
... | just _ | nothing | _ = E.refl
... | nothing | _ | _ = E.refl
valid (assoc₁ {i = i} {v = v} {y} {r}) xs with eval v ([]) | eval y (take i xs) | eval r (drop i xs)
... | just (f ∷ []) | just _ | just _ = E.refl
... | just (f ∷ []) | just _ | nothing = E.refl
... | just _ | nothing | _ = E.refl
... | nothing | _ | _ = E.refl
valid (assoc₂ {i = i} {v = v} {y} {r}) (v₁ ∷ xs) with eval v (v₁ ∷ []) | eval y (take i xs) | eval r (drop i xs)
... | just (f ∷ []) | just _ | just _ = E.refl
... | just (f ∷ []) | just _ | nothing = E.refl
... | just _ | nothing | _ = E.refl
... | nothing | _ | _ = E.refl
valid (shuffle {i} {j} {k} {l}) xs = unroute i j k l xs
valid (route-around {i} {j} {k} {l} {a} {b} {c} {d} F H J K′) xs =
  blocks (i + j) (k + l) (blocks i j (λ p q → blocks k l (λ u v →
  E.trans (cong (_>>= switch a b c d) (both-four (eval F) (eval H) (eval J) (eval K′) p q u v))
    (E.trans (sw-m (eval F p) (eval H q) (eval J u) (eval K′ v))
     (E.sym (E.trans (cong (_>>= eval ((F ⊗ J) ⊗ (H ⊗ K′))) (sw-ok p q u v))
      (both-four (eval F) (eval J) (eval H) (eval K′) p u q v))))))) xs
valid (duplicate H i j) xs =
  blocks i j (λ u v → E.trans (du H i j u v)
    (E.sym (cong (_>>= switch i i j j) (both (eval (dup H i)) (eval (dup H j)) u v)))) xs
valid (natural {i} {j} {k} {l} {F} {H}) xs = blocks i k (λ x y →
   E.trans (cong (_>>= block j l) (both (eval F) (eval H) x y))
    (E.trans (flip-m (eval F x) (eval H y))
       (E.sym (E.trans (cong (_>>= eval (H ⊗ F)) (β-ok x y)) (both (eval H) (eval F) y x))))) xs
valid swap0 [] = E.refl
valid swap1 (a ∷ b ∷ []) = E.refl
valid (dup-swap H i) xs = dup-s H i xs
valid (dup-cong-s H) (a ∷ b ∷ []) with eval H (a ∷ []) | eval H (b ∷ [])
... | just (v ∷ r ∷ []) | just (q ∷ t ∷ []) = E.refl
... | just _ | nothing = E.refl
... | nothing | just _ = E.refl
... | nothing | nothing = E.refl
valid (du1 H) (a ∷ []) with eval H (a ∷ [])
... | just (v ∷ r ∷ []) = E.refl
... | nothing = E.refl
valid (du2 H) (a ∷ b ∷ []) with eval H (a ∷ []) | eval H (b ∷ [])
... | just (v ∷ r ∷ []) | just (q ∷ t ∷ []) = E.refl
... | just _ | nothing = E.refl
... | nothing | just _ = E.refl
... | nothing | nothing = E.refl
valid (arrange {v} {U} {Y}) (a ∷ b ∷ []) with eval v []
... | nothing = E.refl
... | just (t ∷ []) with eval U (a ∷ t ∷ []) | eval Y (b ∷ t ∷ []) in ys
...   | nothing | _ = E.refl
...   | just (v ∷ r ∷ []) | nothing rewrite ys = E.refl
...   | just (v ∷ r ∷ []) | just (q ∷ z ∷ []) rewrite ys = E.refl
valid (send {v}) (x ∷ []) with eval v []
... | just (r ∷ []) = E.refl
... | nothing = E.refl
valid (bare {v}) [] with eval v []
... | just (r ∷ []) = E.refl
... | nothing = E.refl
valid (bareT {v}) (a ∷ []) with eval v (a ∷ [])
... | just [] = E.refl
... | nothing = E.refl
