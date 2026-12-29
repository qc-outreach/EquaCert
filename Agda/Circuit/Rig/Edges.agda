{-# OPTIONS --safe #-}
module Circuit.Rig.Edges where

open import Circuit.Rig.Move public
import Relation.Binary.PropositionalEquality as E
import Data.Vec.Base
open import Data.Empty using (⊥-elim)
open import Data.Bool.Properties using (_≟_)
open import Relation.Nullary using (yes ; no)

private variable
  n : ℕ
  a b d : Bool
  x y u v p q : U n

-- An edge flips the first bit with the indicated suffix, or lies
-- entirely in one of the two faces of the cube.
data Edge : ℕ → Set where
  top : Bits n → Edge (suc n)
  face : Bool → Edge n → Edge (suc n)

front : Bits n → U (suc n)
front [] = X
front (a ∷ s) = S · C a (front s) · S

gate : Edge n → U n
gate (top s) = front s
gate (face a e) = C a (gate e)

point : Edge n → Bool → Bits n
point (top s) b = b ∷ s
point (face a e) b = a ∷ point e b

around : M S (S · x · S) x
around = cancel ss

around′ : M S x (S · x · S)
around′ = unmove ss around

ci² : (a : Bool) → x · x ≈ I → C a x · C a x ≈ I
ci² a t = sym (cd a) ∙ c a t ∙ ci a

fi² : (s : Bits n) → front s · front s ≈ I
fi² [] = xx
fi² (a ∷ s) = clear ss (across around around ∙ ci² a (fi² s) ⊙ r ∙ il ∙ sym ir)

inv : (e : Edge n) → gate e · gate e ≈ I
inv (top s) = fi² s
inv (face a e) = ci² a (inv e)

-- A single transport lemma works for both Coxeter relations.
data Kind : Set where far near : Kind

R : Kind → U n → U n → Set
R far x y = x · y ≈ y · x
R near x y = x · y · x ≈ y · x · y

under : (k : Kind) (a : Bool) → R k x y → R k (C a x) (C a y)
under far a e = cc a e
under near a e = sym (cd a ∙ r ⊙ cd a) ∙ c a e ∙ cd a ∙ r ⊙ cd a

Left : U n → Set
Left p = ∀ {f g} → p · f ≈ p · g → f ≈ g

pull : (k : Kind) → Left p → M p x u → M p y v → R k u v → R k x y
pull far t m h e = t (across m h ∙ e ⊙ r ∙ sym (across h m))
pull near t m h e = t (across m (across h m) ∙ e ⊙ r ∙ sym (across h (across m h)))

-- The opposite CNOTs braid. The left triple is (g), and the
-- right triple is its conjugate by the structural swap.
positive : R near (C true (X {zero})) (S · C true X · S)
positive = eq ∙ sym (clear ss
  (across around (across around′ around) ∙ eq ⊙ r))
  where
  eq : C true (X {zero}) · (S · C true X · S) · C true X ≈ S
  eq = r ⊙ (assoc ∙ r ⊙ assoc) ∙ swap

-- X on the first wire toggles the first polarity.
on-first : M (X {suc n}) (S · C b X · S) (S · C b X · S)
on-first = push (sym sx) ∙ r ⊙ push (lift _ r) ∙ r ⊙ r ⊙ sym (unmove ss sx) ∙
           r ⊙ sym assoc ∙ sym assoc

on-second : M (L (X {n})) (S · C b X · S) (S · C (not b) X · S)
on-second = push (sym (unmove ss sx)) ∙ r ⊙ push (toggle _) ∙ r ⊙ r ⊙ sym sx ∙
            r ⊙ sym assoc ∙ sym assoc

base1 : (b : Bool) → R near (C true (X {zero})) (S · C b X · S)
base1 true = positive
base1 false = pull near (clear (sym ld ∙ l xx ∙ li)) (lift true r) on-second positive
base : (a b : Bool) → R near (C a (X {zero})) (S · C b X · S)
base true b = base1 b
base false b = pull near (clear xx) (toggle false) on-first (base1 b)

-- Rotate the third wire into first position to expose a common
-- control. Coherence (h) and structural braid are the key steps.
rot : U (suc (suc (suc n)))
rot = S · L S

rot-inj : Left (rot {n})
rot-inj e = clear (sym ld ∙ l ss ∙ li) (clear ss (sym assoc ∙ e ∙ assoc))

rot-first : ∀ a b (s : Bits n) →
            M rot (C a (front (b ∷ s))) (C b (C a (front s)))
rot-first a b s = chain (switch a b) (lift a around)

rot-second : ∀ a b (s : Bits n) →
             M rot (front (a ∷ b ∷ s)) (C b (front (a ∷ s)))
rot-second a b s = across rotS (across (rot-first a b s) rotS) ∙
  fold-b ⊙ r
  where
  rotS : M rot S (L S)
  rotS = assoc ∙ braid
  fold-b : L S · C b (C a (front s)) · L S ≈ C b (front (a ∷ s))
  fold-b = out (sym ld ∙ l ss ∙ li) (lift b around′)

-- For the second strand the lifted structural swaps must also be
-- moved under control using complementarity.

import Data.Vec.Base
near2 : ∀ a b (s : Bits n) →
        R near (C a (front s)) (front (b ∷ s))
near2 a b [] = base a b
near2 a b (d ∷ s) = pull near rot-inj (rot-first a d s) (rot-second b d s)
                           (under near d (near2 a b s))

far2 : ∀ a b (s t : Bits n) → s ≢ t →
       R far (C a (front s)) (front (b ∷ t))
far2 a b [] [] ne = ⊥-elim (ne E.refl)
far2 a b (d ∷ s) (e ∷ t) ne with d ≟ e
... | yes E.refl = pull far rot-inj (rot-first a d s) (rot-second b d t)
                         (under far d (far2 a b s t (λ eq → ne (E.cong (d ∷_) eq))))
... | no h = pull far rot-inj (rot-first a d s) (rot-second b e t) (separate d e h)

miss : ∀ a (e : Edge n) (s : Bits n) → (∀ b → point e b ≢ s) →
       R far (C a (gate e)) (front s)
miss a (top t) (b ∷ s) h = far2 a b t s (λ p → h b (E.cong (b ∷_) p))
miss a (face d e) (b ∷ s) h with d ≟ b
... | no ne = pull far (clear ss) (switch a d) around (separate d b ne)
... | yes E.refl = pull far (clear ss) (switch a d) around
                       (under far d (miss a e s λ t p → h t (E.cong (d ∷_) p)))

hit : ∀ a (e : Edge n) b → R near (C a (gate e)) (front (point e b))
hit a (top t) b = near2 a b t
hit a (face d e) b = pull near (clear ss) (switch a d) around (under near d (hit a e b))

parallel : (s t : Bits n) → s ≢ t → R far (front s) (front t)
parallel [] [] ne = ⊥-elim (ne E.refl)
parallel (a ∷ s) (b ∷ t) ne with a ≟ b
... | no h = pull far (clear ss) around around (separate a b h)
... | yes E.refl = pull far (clear ss) around around
                      (under far a (parallel s t (λ eq → ne (E.cong (a ∷_) eq))))

disjoint : (e f : Edge n) → (∀ a b → point e a ≢ point f b) →
           R far (gate e) (gate f)
disjoint (top s) (top t) h = parallel s t (λ eq → h true true (E.cong (true ∷_) eq))
disjoint (top s) (face b f) h = sym (miss b f s (λ a eq → h b a (E.cong (b ∷_) (E.sym eq))))
disjoint (face a e) (top t) h = miss a e t (λ b eq → h b a (E.cong (a ∷_) eq))
disjoint (face a e) (face b f) h with a ≟ b
... | no ne = separate a b ne
... | yes E.refl = under far a (disjoint e f λ u v eq → h u v (E.cong (a ∷_) eq))

adjacent : (e f : Edge n) (a b : Bool) → point e a ≡ point f b →
           R near (gate e) (gate f)
adjacent (top s) (top .s) a .a E.refl = r
adjacent (top .(point f b)) (face .a f) a b E.refl = sym (hit a f b)
adjacent (face .b e) (top .(point e a)) a b E.refl = hit b e a
adjacent (face d e) (face g f) a b eq with E.cong Data.Vec.Base.head eq
... | E.refl = under near d (adjacent e f a b (E.cong Data.Vec.Base.tail eq))
