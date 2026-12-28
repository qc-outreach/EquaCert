{-# OPTIONS --safe --cubical-compatible #-}

-- All widths, all dyadic precisions. CX and R are the only letters.
-- This is a block presentation with two semantic side conditions,
-- not a finite local axiomatisation. Neither rule compares general words.
open import Data.Nat.Base using (ℕ ; _+_ ; _^_ ; _%_)
module Circuit.Pilots.Dyadic (n k : ℕ) where

open import Data.Bool.Base using (Bool ; false ; true ; _xor_ ; if_then_else_)
open import Data.Fin.Base using (Fin)
open import Data.Nat.DivMod using (%-distribˡ-+)
open import Data.Nat.Properties using (+-identityʳ ; +-assoc ; m^n≢0)
open import Data.Product.Base using (_×_ ; _,_)
open import Data.Vec.Base using (Vec ; lookup ; updateAt)
open import Data.Vec.Properties using (lookup∘updateAt′ ; updateAt-updateAt-local ; updateAt-id)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_ ; _≢_)
open import Word.Base using (Word ; [_]ʷ ; ε ; _•_ ; WRel)
import Presentation.Base as PB

Bits = Vec Bool n

data Gate : Set where
  cx : (i j : Fin n) → i ≢ j → Gate
  rot : Fin n → Gate

W = Word Gate
private variable
  u v w a b c d : W

-- On |x⟩ the output is |bits w x⟩ multiplied by the power of the
-- primitive 2^k-th root encoded by phase w x. The exponent is exact.
bits : W → Bits → Bits
bits ε x = x
bits [ cx i j _ ]ʷ x = updateAt x j (lookup x i xor_)
bits [ rot i ]ʷ x = x
bits (u • v) x = bits v (bits u x)

power : W → Bits → ℕ
power ε x = 0
power [ cx i j _ ]ʷ x = 0
power [ rot i ]ʷ x = if lookup x i then 1 else 0
power (u • v) x = power u x + power v (bits u x)

res : ℕ → ℕ
res a = (a % (2 ^ k)) {{m^n≢0 2 k}}

phase : W → Bits → ℕ
phase w x = res (power w x)

infix 4 _≃_
_≃_ : WRel Gate
u ≃ v = ∀ x → bits u x ≡ bits v x × phase u x ≡ phase v x

-- Linear and diagonal blocks are recognised by syntax.
data Linear : W → Set where
  skip : Linear ε
  add : ∀ i j neq → Linear [ cx i j neq ]ʷ
  chain : Linear u → Linear v → Linear (u • v)

rev : W → W
rev ε = ε
rev [ g ]ʷ = [ g ]ʷ
rev (u • v) = rev v • rev u

reverse-linear : Linear u → Linear (rev u)
reverse-linear skip = skip
reverse-linear (add i j neq) = add i j neq
reverse-linear (chain p q) = chain (reverse-linear q) (reverse-linear p)

xor² : ∀ a b → (a xor (a xor b)) ≡ b
xor² false b = E.refl
xor² true false = E.refl
xor² true true = E.refl

undo : Linear u → ∀ x → bits (rev u) (bits u x) ≡ x
undo skip x = E.refl
undo (add i j neq) x rewrite lookup∘updateAt′ i j {f = (lookup x i xor_)} neq x =
  E.trans (updateAt-updateAt-local j {h = λ y → y} x (xor² (lookup x i) (lookup x j)))
          (updateAt-id j x)
undo (chain {u} p q) x rewrite undo q (bits u x) = undo p x

no-phase : Linear u → ∀ x → power u x ≡ 0
no-phase skip x = E.refl
no-phase (add i j neq) x = E.refl
no-phase (chain {u} p q) x rewrite no-phase p x = no-phase q (bits u x)

data Diagonal : W → Set where
  idle : Diagonal ε
  shift : ∀ i → Diagonal [ rot i ]ʷ
  combine : Diagonal u → Diagonal v → Diagonal (u • v)
  parity : Linear u → Diagonal v → Diagonal (u • (v • rev u))

fixed : Diagonal u → ∀ x → bits u x ≡ x
fixed idle x = E.refl
fixed (shift i) x = E.refl
fixed (combine p q) x rewrite fixed p x = fixed q x
fixed (parity {u} p q) x rewrite fixed q (bits u x) = undo p x

data Rule : WRel Gate where
  linear : Linear u → Linear v → (∀ x → bits u x ≡ bits v x) → Rule u v
  diagonal : Diagonal u → Diagonal v → (∀ x → phase u x ≡ phase v x) → Rule u v

open PB Rule public

check : Rule u v → u ≃ v
check (linear p q eq) x = eq x , E.cong res (E.trans (no-phase p x) (E.sym (no-phase q x)))
check (diagonal p q eq) x = E.trans (fixed p x) (E.sym (fixed q x)) , eq x

distrib : ∀ a b → res (a + b) ≡ res (res a + res b)
distrib a b = %-distribˡ-+ a b (2 ^ k) {{m^n≢0 2 k}}

then-eq : a ≃ b → c ≃ d → (a • c) ≃ (b • d)
then-eq {a} {b} {c} {d} p q x with p x
... | z , e rewrite z with q (bits b x)
...   | f , g = f , E.trans (distrib (power a x) (power c (bits b x)))
    (E.trans (E.cong res (E.cong₂ _+_ e g)) (E.sym (distrib (power b x) (power d (bits b x)))))

sym-eq : a ≃ b → b ≃ a
sym-eq p x with p x
... | f , g = E.sym f , E.sym g

trans-eq : a ≃ b → b ≃ c → a ≃ c
trans-eq p q x with p x | q x
... | f , g | h , i = E.trans f h , E.trans g i

sound : u ≈ v → u ≃ v
sound (axiom p) = check p
sound refl x = E.refl , E.refl
sound (sym {w} {v} p) = sym-eq {w} {v} (sound p)
sound (trans {w} {v} {u} p q) = trans-eq {w} {v} {u} (sound p) (sound q)
sound (cong {w} {w′} {v} {v′} p q) = then-eq {w} {w′} {v} {v′} (sound p) (sound q)
sound (assoc {w} {v} {u}) x =
  E.refl , E.cong res (+-assoc (power w x) (power v (bits w x)) (power u (bits v (bits w x))))
sound left-unit x = E.refl , E.refl
sound (right-unit {w}) x = E.refl , E.cong res (+-identityʳ (power w x))

-- Move each permutation right, leaving a conjugated diagonal behind.
redo : Linear u → ∀ x → bits u (bits (rev u) x) ≡ x
redo skip x = E.refl
redo (add i j neq) x = undo (add i j neq) x
redo (chain {v = v} p q) x rewrite redo p (bits (rev v) x) = redo q x

pass : Linear u → ∀ v → (u • v) ≈ ((u • (v • rev u)) • u)
pass {u} p v = trans (cong refl (trans (sym right-unit) (cong refl (sym cancel))))
                     (trans (cong refl (sym assoc)) (sym assoc))
  where
    cancel : (rev u • u) ≈ ε
    cancel = axiom (linear (chain (reverse-linear p) p) skip (redo p))

record Split (w : W) : Set where
  constructor form
  field
    {diag lin} : W
    left : Diagonal diag
    right : Linear lin
    reduce : w ≈ (diag • lin)

normalize : ∀ w → Split w
normalize ε = form idle skip (sym left-unit)
normalize [ cx i j neq ]ʷ = form idle (add i j neq) (sym left-unit)
normalize [ rot i ]ʷ = form (shift i) skip (sym right-unit)
normalize (u • v) with normalize u | normalize v
... | form p q e | form {diag = t} r s f =
  form (combine p (parity q r)) (chain q s)
    (trans (cong e f)
    (trans assoc
    (trans (cong refl (sym assoc))
    (trans (cong refl (cong (pass q t) refl))
    (trans (cong refl assoc) (sym assoc))))))

-- The two blocks can be checked separately. No syntactic uniqueness
-- is needed within either class.
read-bits : Diagonal a → ∀ b x → bits (a • b) x ≡ bits b x
read-bits p b x rewrite fixed p x = E.refl

read-phase : ∀ a → Linear b → ∀ x → phase (a • b) x ≡ phase a x
read-phase a q x rewrite no-phase q (bits a x) | +-identityʳ (power a x) = E.refl

join : Diagonal a → Linear b → Diagonal c → Linear d →
       (a • b) ≃ (c • d) → (a • b) ≈ (c • d)
join {a} {b} {c} {d} p q r s eq =
  cong (axiom (diagonal p r phases)) (axiom (linear q s outputs))
  where
    phases : ∀ x → phase a x ≡ phase c x
    phases x with eq x
    ... | _ , h = E.trans (E.sym (read-phase a q x)) (E.trans h (read-phase c s x))

    outputs : ∀ x → bits b x ≡ bits d x
    outputs x with eq x
    ... | h , _ = E.trans (E.sym (read-bits p b x)) (E.trans h (read-bits r d x))

complete : u ≃ v → u ≈ v
complete {u} {v} eq with normalize u | normalize v
... | form {a} {b} p q e | form {c} {d} r s f =
  trans e (trans (join p q r s same) (sym f))
  where
    same : (a • b) ≃ (c • d)
    same = trans-eq {a • b} {u} {c • d} (sound (sym e))
                    (trans-eq {u} {v} {c • d} eq (sound f))

-- A mixed-word consequence. A rotation on the control commutes with CX.
commute : ∀ i j neq → let x = [ cx i j neq ]ʷ
                          r = [ rot i ]ʷ
                      in (x • r) ≈ (r • x)
commute i j neq = complete λ xs → E.refl , phases xs
  where
    phases : ∀ xs → phase ([ cx i j neq ]ʷ • [ rot i ]ʷ) xs ≡
                    phase ([ rot i ]ʷ • [ cx i j neq ]ʷ) xs
    phases xs rewrite lookup∘updateAt′ i j {f = (lookup xs i xor_)} neq xs
                    | +-identityʳ (power [ rot i ]ʷ xs) = E.refl

-- Exhaustive decision procedure for small widths. A positive result
-- carries a formal derivation. A negative result refutes derivability.
open import Data.Bool.Properties using () renaming (_≟_ to bit?)
open import Data.Nat.Properties using () renaming (_≟_ to nat?)
open import Data.Nat.Base using (suc)
open import Data.Vec.Base using ([] ; _∷_)
open import Data.Vec.Properties using (≡-dec)
open import Relation.Nullary.Decidable.Core using (Dec ; yes ; no)

private
  all-bits : ∀ {m} (P : Vec Bool m → Set) → (∀ x → Dec (P x)) → Dec (∀ x → P x)
  all-bits {0} P dec with dec []
  ... | yes p = yes λ { [] → p }
  ... | no p = no λ h → p (h [])
  all-bits {suc m} P dec with all-bits {m} (λ xs → P (false ∷ xs)) (λ xs → dec (false ∷ xs))
  ... | no p = no λ h → p (λ xs → h (false ∷ xs))
  ... | yes p with all-bits {m} (λ xs → P (true ∷ xs)) (λ xs → dec (true ∷ xs))
  ...   | no q = no λ h → q (λ xs → h (true ∷ xs))
  ...   | yes q = yes λ { (false ∷ xs) → p xs ; (true ∷ xs) → q xs }

  compare-at : ∀ u v x → Dec (bits u x ≡ bits v x × phase u x ≡ phase v x)
  compare-at u v x with ≡-dec bit? (bits u x) (bits v x) | nat? (phase u x) (phase v x)
  ... | yes p | yes q = yes (p , q)
  ... | no p  | _     = no λ { (h , _) → p h }
  ... | _     | no q  = no λ { (_ , h) → q h }

decide : ∀ u v → Dec (u ≈ v)
decide u v with all-bits (λ x → bits u x ≡ bits v x × phase u x ≡ phase v x) (compare-at u v)
... | yes p = yes (complete {u} {v} p)
... | no p = no λ e → p (sound e)
