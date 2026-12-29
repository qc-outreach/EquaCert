{-# OPTIONS --safe #-}
module Circuit.Rig.Path where

open import Circuit.Rig.Edges public
open import Data.Fin.Base public using (Fin ; _↑ˡ_ ; _↑ʳ_) renaming (zero to z ; suc to s)
open import Data.Fin.Base using (splitAt)
import Data.Fin.Properties as F
open import Data.Product.Base public using (Σ ; _×_ ; _,_ ; proj₁ ; proj₂ ; ∃)
open import Data.Sum.Base using (inj₁ ; inj₂ ; [_,_]′)
open import Data.Bool.Properties using (_≟_)
open import Relation.Nullary using (yes ; no)
open import Relation.Binary.PropositionalEquality as E using (refl ; cong ; trans)
open import Data.Empty using (⊥-elim)

private variable
  m n : ℕ
  a b : Bool

-- Consecutive indices. Reflect entire paths, not individual vertex
-- numbers: this avoids an off-by-one in the edge version of (3).
data Next : ∀ {m} → Fin m → Fin m → Set where
  start : Next {suc (suc m)} z (s z)
  more : ∀ {i j : Fin m} → Next i j → Next (s i) (s j)

left : ∀ {i j : Fin m} → Next i j → ∀ r → Next (i ↑ˡ r) (j ↑ˡ r)
left start t = start
left (more q) t = more (left q t)

right : ∀ len {i j : Fin m} → Next i j → Next (len ↑ʳ i) (len ↑ʳ j)
right zero q = q
right (suc len) q = more (right len q)

last : ∀ k → Fin (suc k)
last zero = z
last (suc k) = s (last k)

seam : ∀ k len → Next (last k ↑ˡ suc len) (suc k ↑ʳ z)
seam zero len = start
seam (suc k) len = more (seam k len)

data Cut (k len : ℕ) : Fin (suc k + suc len) → Fin (suc k + suc len) → Set where
  first : ∀ {i j : Fin (suc k)} → Next i j → Cut k len (i ↑ˡ suc len) (j ↑ˡ suc len)
  mid : Cut k len (last k ↑ˡ suc len) (suc k ↑ʳ z)
  second : ∀ {i j : Fin (suc len)} → Next i j → Cut k len (suc k ↑ʳ i) (suc k ↑ʳ j)

cut : ∀ k len {i j} → Next i j → Cut k len i j
cut zero len start = mid
cut zero len (more q) = second q
cut (suc k) len start = first start
cut (suc k) len (more q) with cut k len q
... | first p = first (more p)
... | mid = mid
... | second p = second p

-- card n = 2ⁿ, definitionally a successor at every width.
pred : ℕ → ℕ
pred zero = zero
pred (suc n) = pred n + suc (pred n)

card : ℕ → ℕ
card n = suc (pred n)

Ix : ℕ → Set
Ix n = Fin (card n)

code : (n : ℕ) → Bool → Ix n → Bits n
code zero b _ = []
code (suc n) b i = [ (λ j → b ∷ code n false j) , (λ j → not b ∷ code n true j) ]′
                     (splitAt (card n) i)

lo : ∀ n b i → code (suc n) b (i ↑ˡ card n) ≡ b ∷ code n false i
lo n b i rewrite F.splitAt-↑ˡ (card n) i (card n) = refl

hi : ∀ n b i → code (suc n) b (card n ↑ʳ i) ≡ not b ∷ code n true i
hi n b i rewrite F.splitAt-↑ʳ (card n) (card n) i = refl

index : (b : Bool) → Bits n → Ix n
index b [] = z
index {suc n} b (d ∷ xs) with b ≟ d
... | yes _ = index false xs ↑ˡ card n
... | no _ = card n ↑ʳ index true xs

other : ∀ b d → b ≢ d → not b ≡ d
other true false _ = refl
other false true _ = refl
other true true h = ⊥-elim (h refl)
other false false h = ⊥-elim (h refl)

onto : ∀ b (xs : Bits n) → code n b (index b xs) ≡ xs
onto b [] = refl
onto {suc n} b (d ∷ xs) with b ≟ d
... | yes refl = trans (lo n b _) (cong (b ∷_) (onto false xs))
... | no ne = trans (hi n b _) (E.cong₂ _∷_ (other b d ne) (onto true xs))

inverse : ∀ n b i → index b (code n b i) ≡ i
inverse zero b z = refl
inverse (suc n) b i with splitAt (card n) i in eq
... | inj₁ j with b ≟ b
...   | yes _ = trans (cong (_↑ˡ card n) (inverse n false j)) (F.splitAt⁻¹-↑ˡ eq)
...   | no h = ⊥-elim (h refl)
inverse (suc n) b i | inj₂ j with b ≟ not b
...   | no _ = trans (cong (card n ↑ʳ_) (inverse n true j)) (F.splitAt⁻¹-↑ʳ eq)
...   | yes h = ⊥-elim (neq b h)
  where
  neq : ∀ x → x ≢ not x
  neq true ()
  neq false ()

inj : ∀ n b {i j} → code n b i ≡ code n b j → i ≡ j
inj n b {i} {j} eq = trans (E.sym (inverse n b i)) (trans (cong (index b) eq) (inverse n b j))

end : ∀ n b → code n b (last (pred n)) ≡ code n (not b) z
end zero b = refl
end (suc n) b = trans (cong (code (suc n) b) (fin-end (pred n) (pred n)))
                    (trans (hi n b (last (pred n))) (cong (not b ∷_) (end n true)))
  where
  fin-end : ∀ m k → last (m + suc k) ≡ (suc m ↑ʳ last k)
  fin-end zero k = refl
  fin-end (suc m) k = cong s (fin-end m k)

record Link (x y : Bits n) : Set where
  constructor link
  field
    edge : Edge n
    side : Bool
    fst : point edge side ≡ x
    snd : point edge (not side) ≡ y
open Link public

both : ∀ {x y u v : Bits n} → x ≡ u → y ≡ v → Link u v → Link x y
both refl refl h = h

pref : ∀ a {x y : Bits n} → Link x y → Link (a ∷ x) (a ∷ y)
pref a (link e b p q) = link (face a e) b (cong (a ∷_) p) (cong (a ∷_) q)

walk : ∀ n b {i j} → Next i j → Link (code n b i) (code n b j)
walk zero b (more {i = ()} _)
walk (suc n) b q with cut (pred n) (pred n) q
... | first {i} {j} p = both (lo n b i) (lo n b j) (pref b (walk n false p))
... | second {i} {j} p = both (hi n b i) (hi n b j) (pref (not b) (walk n true p))
... | mid = link (top (code n true z)) b
  (trans (cong (b ∷_) (E.sym (end n false))) (E.sym (lo n b (last (pred n)))))
  (E.sym (hi n b z))

import Data.Vec.Base as V
dist : ∀ x → x ≢ not x
dist true ()
dist false ()

unique : (e f : Edge n) (a b : Bool) → point e a ≡ point f b →
         point e (not a) ≡ point f (not b) → e ≡ f
unique (top xs) (top .xs) a .a refl q = refl
unique (top .(point f b)) (face .a f) a b refl q = ⊥-elim (dist a (E.sym (cong V.head q)))
unique (face .b e) (top .(point e a)) a b refl q = ⊥-elim (dist b (cong V.head q))
unique (face d e) (face g f) a b p q with cong V.head p
... | refl = cong (face d) (unique e f a b (cong V.tail p) (cong V.tail q))

On : Bool → Edge n → Set
On {n} b e = ∃ λ i → ∃ λ j → Next i j ×
              (∃ λ d → (point e d ≡ code n b i) × (point e (not d) ≡ code n b j))

in-left : ∀ b {e : Edge n} → On false e → On b (face b e)
in-left {n} b (i , j , p , d , h , k) =
  (i ↑ˡ card n) , (j ↑ˡ card n) , left p (card n) , d ,
  trans (cong (b ∷_) h) (E.sym (lo n b i)) , trans (cong (b ∷_) k) (E.sym (lo n b j))

in-right : ∀ b {e : Edge n} → On true e → On b (face (not b) e)
in-right {n} b (i , j , p , d , h , k) =
  (card n ↑ʳ i) , (card n ↑ʳ j) , right (card n) p , d ,
  trans (cong (not b ∷_) h) (E.sym (hi n b i)) , trans (cong (not b ∷_) k) (E.sym (hi n b j))

bridge : ∀ n b → On b (top (code n true z))
bridge n b = (last (pred n) ↑ˡ card n) , (card n ↑ʳ z) , seam (pred n) (pred n) , b ,
  trans (cong (b ∷_) (E.sym (end n false))) (E.sym (lo n b (last (pred n)))) , E.sym (hi n b z)

-- Regression at the first reflected edge: θ₂,₂ acts on 11 and 10.
reflected : code 2 false (s (s z)) ≡ true ∷ true ∷ [] ×
            code 2 false (s (s (s z))) ≡ true ∷ false ∷ []
reflected = refl , refl
