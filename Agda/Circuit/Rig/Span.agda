{-# OPTIONS --safe #-}
module Circuit.Rig.Span where
open import Circuit.Rig.Path public

private variable
  n : ℕ
  p x y u v : U n

-- Translate the suffix by a bitwise mask. The bitwise flips need
-- no controls. Conjugating one bridge by them gives all bridges.
bit : ∀ {n} → Bool → Bool → U (suc n)
bit false false = I
bit true true = I
bit false true = X
bit true false = X

mask : Bits n → Bits n → U n
mask [] [] = I
mask (a ∷ xs) (b ∷ ys) = bit a b · L (mask xs ys)

bit-move : ∀ a b → M (bit a b) (C a x) (C b x)
bit-move true true = mi
bit-move true false = toggle true
bit-move false true = toggle false
bit-move false false = mi

bit-swap : ∀ a b → L (bit {n} a b) · S ≈ S · bit a b
bit-swap true true = li ⊙ r ∙ mi
bit-swap false false = li ⊙ r ∙ mi
bit-swap true false = sym (unmove ss sx)
bit-swap false true = sym (unmove ss sx)

bit-swap′ : ∀ a b → bit {suc n} a b · S ≈ S · L (bit a b)
bit-swap′ true true = mi ∙ r ⊙ sym li
bit-swap′ false false = mi ∙ r ⊙ sym li
bit-swap′ true false = sym sx
bit-swap′ false true = sym sx

move-bit : ∀ {x : U (suc n)} a b → M (L (bit a b)) (S · C a x · S) (S · C b x · S)
move-bit a b = push (bit-swap a b) ∙ r ⊙ push (bit-move a b) ∙
               r ⊙ r ⊙ bit-swap′ a b ∙ r ⊙ sym assoc ∙ sym assoc

move-mask : (xs ys : Bits n) → M (L (mask xs ys)) (front xs) (front ys)
move-mask [] [] = li ⊙ r ∙ mi ∙ r ⊙ sym li
move-mask (a ∷ xs) (b ∷ ys) = ld ⊙ r ∙
  chain (move-bit a b) (across (sym sl) (across (lift a (move-mask xs ys)) (sym sl))) ∙
  r ⊙ sym ld

invert : U n → U n
invert I = I
invert X = X
invert S = S
invert (L f) = L (invert f)
invert (C a f) = C a (invert f)
invert (f · g) = invert g · invert f

section : (f : U n) → f · invert f ≈ I
section I = il
section X = xx
section S = ss
section (L f) = sym ld ∙ l (section f) ∙ li
section (C a f) = sym (cd a) ∙ c a (section f) ∙ ci a
section (f · g) = assoc ∙ r ⊙ (sym assoc ∙ section g ⊙ r ∙ il) ∙ section f

-- Closure under composition and derivable replacement.
record Closed (P : U n → Set) : Set where
  field
    mul : ∀ {f g} → P f → P g → P (f · g)
    rep : ∀ {f g} → f ≈ g → P f → P g

around-mul : ∀ {u v : U (suc (suc n))} → (S · u · S) · (S · v · S) ≈ S · (u · v) · S
around-mul = assoc ∙ r ⊙ assoc ∙ r ⊙ r ⊙ cancel ss ∙ r ⊙ sym assoc

open Closed

-- A whole bank of fully specified controls can be removed by (e).
-- This proof works in any enclosing gate context.
all-x : ∀ {P : U (suc n) → Set} → Closed P → ((s₀ : Bits n) → P (front s₀)) → P X
all-x {n = zero} cl on = on []
all-x {n = suc k} {P} cl on = rep cl (around-mul ∙ r ⊙ split ⊙ r ∙ out ss sx)
                           (mul cl (one false) (one true))
  where
  one : ∀ a → P (S · C a X · S)
  one a = all-x {n = k} {P = λ f → P (S · C a f · S)}
    (record { mul = λ p q → rep cl (around-mul ∙ r ⊙ sym (cd a) ⊙ r) (mul cl p q)
            ; rep = λ h → rep cl (r ⊙ c a h ⊙ r) })
    (λ xs → on (a ∷ xs))

-- If the two faces can already implement every circuit, the
-- single bridge between them suffices to generate the full cube.
module Join {n : ℕ} (P : U (suc n) → Set) (cl : Closed P)
            (corners : ∀ a f → P (C a f))
            (midpoint : Bits n) (start-at : P (front midpoint)) where
  idle : (f : U n) → P (L f)
  idle f = rep cl split (mul cl (corners false f) (corners true f))

  all-front : (xs : Bits n) → P (front xs)
  all-front xs = rep cl
    (sym assoc ∙ move-mask midpoint xs ⊙ r ∙ assoc ∙
      r ⊙ (sym ld ∙ l (section (mask midpoint xs)) ∙ li) ∙ ir)
    (mul cl (idle (mask midpoint xs)) (mul cl start-at (idle (invert (mask midpoint xs)))))

swap-gen : ∀ {P : U (suc (suc n)) → Set} → Closed P →
           P (C true X) → ((xs : Bits (suc n)) → P (front xs)) → P S
swap-gen {n} {P} cl cx fronts =
  rep cl (r ⊙ (assoc ∙ r ⊙ assoc) ∙ swap)
     (mul cl cx (mul cl reverse-cx cx))
  where
  reverse-cx : P (S · C true X · S)
  reverse-cx = all-x {n} {P = λ f → P (S · C true f · S)}
    (record { mul = λ p q → rep cl (around-mul ∙ r ⊙ sym (cd true) ⊙ r) (mul cl p q)
            ; rep = λ h → rep cl (r ⊙ c true h ⊙ r) })
    (λ xs → fronts (true ∷ xs))

all : ∀ n {P : U (suc n) → Set} → Closed P → P I → (∀ a f → P (C a f)) →
      ((xs : Bits n) → P (front xs)) → (f : U (suc n)) → P f
all n cl pi cf fr I = pi
all n cl pi cf fr X = all-x cl fr
all (suc n) cl pi cf fr S = swap-gen cl (cf true X) fr
all n cl pi cf fr (L f) = rep cl split (mul cl (cf false f) (cf true f))
all n cl pi cf fr (C a f) = cf a f
all n cl pi cf fr (f · g) = mul cl (all n cl pi cf fr f) (all n cl pi cf fr g)

empty : ∀ {P : U zero → Set} → Closed P → P I → (f : U zero) → P f
empty cl pi I = pi
empty cl pi (f · g) = mul cl (empty cl pi f) (empty cl pi g)

-- Induction with an arbitrary closed predicate lets the induction
-- hypothesis run under positive and negative controls.
span : ∀ n b {P : U n → Set} → Closed P → P I →
       (∀ e → On b e → P (gate e)) → ∀ f → P f
span zero b cl pi edges = empty cl pi
span (suc n) b {P} cl pi edges = all n cl pi corners (Join.all-front P cl corners (code n true z) (edges (top (code n true z)) (bridge n b)))
  where
  sub : ∀ a d → (∀ {e : Edge n} → On d e → On b (face a e)) → ∀ f → P (C a f)
  sub a d h = span n d {P = λ f → P (C a f)}
    (record { mul = λ p q → rep cl (sym (cd a)) (mul cl p q)
            ; rep = λ eq → rep cl (c a eq) })
    (rep cl (sym (ci a)) pi) (λ e on → edges (face a e) (h on))
  cases : ∀ b′ {Q : Bool → Set} → Q b′ → Q (not b′) → ∀ a → Q a
  cases false p q false = p
  cases false p q true = q
  cases true p q false = q
  cases true p q true = p
  corners : ∀ a f → P (C a f)
  corners = cases b {Q = λ a → ∀ f → P (C a f)}
    (sub b false (in-left b)) (sub (not b) true (in-right b))
