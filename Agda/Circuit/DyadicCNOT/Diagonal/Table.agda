{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool ; false ; true ; _xor_ ; not)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Diagonal.Table (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat.Base using (suc ; zero ; _+_ ; _*_)
import Data.Nat.Properties as N
open import Data.Vec.Base using ([] ; _∷_)
import Data.List.Base as L
open import Data.Product.Base using (_,_)
open import Data.Maybe.Base using (just ; nothing)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_)
open import Word.Base using (ε ; _•_ ; _^_)
open import Circuit.DyadicCNOT.Semantics κ₀ using (Bits)
open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Reasoning κ₀ aff
open import Circuit.DyadicCNOT.Powers κ₀ aff
open import Circuit.DyadicCNOT.Soundness κ₀ aff using (sound)
open import Circuit.DyadicCNOT.Count κ₀ aff using (digit ; interchange)
open import Circuit.DyadicCNOT.Linear.Base κ₀ aff using (NZ ; e₀ ; sw ; cx)
open import Circuit.DyadicCNOT.Linear.Semantics κ₀ aff using (dot ; zeros)
open import Circuit.DyadicCNOT.Diagonal.Raw κ₀ aff using (At ; combine ; powAt ; parityAt)
open import Circuit.DyadicCNOT.Diagonal.Calculus κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.Cube κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.Index κ₀ aff
private variable n m : ℕ

-- A full binary tree stores one coefficient for each parity mask.
data Tree : ℕ → Set where
  leaf : ℕ → Tree 0
  node : Tree n → Tree n → Tree (suc n)

infixl 5 _⊕_
_⊕_ : Tree n → Tree n → Tree n
leaf a ⊕ leaf b = leaf (a + b)
node a b ⊕ node c d = node (a ⊕ c) (b ⊕ d)

total : Tree n → ℕ
total (leaf a) = a
total (node a b) = total a + total b

-- false counts odd evaluations, true counts even evaluations.
valAt : Tree n → Bool → Bits n → ℕ
valAt (leaf i) b [] = i * digit b
valAt (node a b) r (i ∷ x) = valAt a r x + valAt b (i xor r) x

odd even : Tree n → Bits n → ℕ
odd a = valAt a false
even a = valAt a true

zero-odd : (t : Tree n) → odd t zeros ≡ 0
zero-odd (leaf i) = N.*-zeroʳ i
zero-odd (node a b) rewrite zero-odd a | zero-odd b = E.refl

partition : (t : Tree n) (x : Bits n) → even t x + odd t x ≡ total t
partition (leaf i) [] rewrite N.*-zeroʳ i | N.*-identityʳ i = N.+-identityʳ i
partition (node a b) (false ∷ x) = E.trans (interchange (even a x) (even b x) (odd a x) (odd b x))
  (E.cong₂ _+_ (partition a x) (partition b x))
partition (node a b) (true ∷ x) = E.trans (interchange (even a x) (odd b x) (odd a x) (even b x))
  (E.cong₂ _+_ (partition a x) (E.trans (N.+-comm (odd b x) (even b x)) (partition b x)))

total-⊕ : (a b : Tree n) → total (a ⊕ b) ≡ total a + total b
total-⊕ (leaf a) (leaf b) = E.refl
total-⊕ (node a b) (node c d) = E.trans (E.cong₂ _+_ (total-⊕ a c) (total-⊕ b d))
                                         (interchange (total a) (total c) (total b) (total d))

val-⊕ : (a b : Tree n) (r : Bool) (x : Bits n) →
        valAt (a ⊕ b) r x ≡ valAt a r x + valAt b r x
val-⊕ (leaf a) (leaf b) r [] = N.*-distribʳ-+ (digit r) a b
val-⊕ (node a b) (node c d) r (i ∷ x) = E.trans
  (E.cong₂ _+_ (val-⊕ a c r x) (val-⊕ b d (i xor r) x)) (interchange (valAt a r x) (valAt c r x) (valAt b (i xor r) x) (valAt d (i xor r) x))

empty : Tree n
empty {zero} = leaf 0
empty {suc n} = node empty empty

single : Mask n → ℕ → Tree n
single {zero} nothing i = leaf i
single {suc n} nothing i = node (single nothing i) empty
single (just e₀) i = node empty (single nothing i)
single (just (sw s)) i = node (single (just s) i) empty
single (just (cx s)) i = node empty (single (just s) i)

table : PE n → Tree n
table L.[] = empty
table ((s , i) L.∷ l) = single (just s) i ⊕ table l

right : F (suc m) n → F m n
right f v = f (add v)

rightD : {f : F (suc m) n} → fieldD f → fieldD (right f)
rightD d v = d (add v)

render : F m n → Tree m → Circuit n
render f (leaf i) = f nothing ^ i
render f (node a b) = render (lo f) a • render (right f) b

renderD : (f : F m n) → fieldD f → (a : Tree m) → Diag (render f a)
renderD f d (leaf i) = diag-power (d nothing) i
renderD f d (node a b) = pair (renderD (lo f) (loD d) a) (renderD (right f) (rightD d) b)

module Product (n : ℕ) where
  open Width n
  open Algebra n
  open Pow n

  render-⊕ : (f : F m n) → fieldD f → (a b : Tree m) →
             render f (a ⊕ b) ≈ render f a • render f b
  render-⊕ f d (leaf i) (leaf j) = pow-+ _ i j
  render-⊕ f d (node a b) (node c e) = trans
    (cong (render-⊕ (lo f) (loD d) a c) (render-⊕ (right f) (rightD d) b e))
    (shuffle _ _ (renderD (lo f) (loD d) c) (renderD (right f) (rightD d) b))

  render-• : (f g : F m n) → fieldD f → fieldD g → (a : Tree m) →
             render (λ v → f v • g v) a ≈ render f a • render g a
  render-• f g p q (leaf i) = pow-• i (comm (p nothing) (q nothing))
  render-• f g p q (node a b) = trans
    (cong (render-• (lo f) (lo g) (loD p) (loD q) a)
          (render-• (right f) (right g) (rightD p) (rightD q) b))
    (shuffle _ _ (renderD (lo g) (loD q) a) (renderD (right f) (rightD p) b))

  render-empty : (f : F m n) → render f empty ≈ ε
  render-empty {zero} f = refl
  render-empty {suc m} f = trans (cong (render-empty (lo f)) (render-empty (right f))) left-unit

  render-single : (f : F m n) (v : Mask m) (i : ℕ) → render f (single v i) ≈ f v ^ i
  render-single {zero} f nothing i = refl
  render-single {suc m} f nothing i = trans
    (cong (render-single (lo f) nothing i) (render-empty (right f))) right-unit
  render-single f (just e₀) i = trans
    (cong (render-empty (lo f)) (render-single (right f) nothing i)) left-unit
  render-single f (just (sw v)) i = trans
    (cong (render-single (lo f) (just v) i) (render-empty (right f))) right-unit
  render-single f (just (cx v)) i = trans
    (cong (render-empty (lo f)) (render-single (right f) (just v) i)) left-unit

  render-prod : (l : PE n) → render ν (table l) ≈ prod l
  render-prod L.[] = render-empty ν
  render-prod ((s , i) L.∷ l) = trans (render-⊕ ν νD (single (just s) i) (table l))
                               (cong (render-single ν (just s) i) (render-prod l))

dot₀ : Mask n → Bits n → Bool
dot₀ nothing x = false
dot₀ (just v) x = dot v x

dot-out : (v : Mask n) (i : Bool) (x : Bits n) → dot₀ (out v) (i ∷ x) ≡ dot₀ v x
dot-out nothing i x = E.refl
dot-out {suc n} (just v) i x = E.refl

dot-add : (v : Mask n) (i : Bool) (x : Bits n) → dot₀ (add v) (i ∷ x) ≡ dot₀ v x xor i
dot-add nothing i x = E.refl
dot-add {suc n} (just v) i x = E.refl

xor-assoc : ∀ a b c → (a xor b) xor c ≡ a xor (b xor c)
xor-assoc false b c = E.refl
xor-assoc true false c = E.refl
xor-assoc true true false = E.refl
xor-assoc true true true = E.refl

read : (t : Tree m) (f : F m n) (x : Bits m) (y : Bits n) (r : Bool) →
       (∀ v → At y (f v) (digit (dot₀ v x xor r))) → At y (render f t) (valAt t r x)
read (leaf i) f [] y r p = powAt {a = f nothing} {digit r} (p nothing) i
read (node a b) f (i ∷ x) y r p = combine {a = render (lo f) a} {render (right f) b}
  {valAt a r x} {valAt b (i xor r) x}
  (read a (lo f) x y r λ v →
    E.subst (λ t → At y (f (out v)) (digit (t xor r))) (dot-out v i x) (p (out v)))
  (read b (right f) x y (i xor r) λ v →
    E.subst (λ t → At y (f (add v)) (digit t))
      (E.trans (E.cong (_xor r) (dot-add v i x)) (xor-assoc (dot₀ v x) i r)) (p (add v)))

read-prod : (l : PE n) (x : Bits n) → At x (prod l) (odd (table l) x)
read-prod {n} l x = E.trans (E.sym (sound (Product.render-prod n l) x)) (read (table l) ν x x false p)
  where
  unit-xor : ∀ a → a xor false ≡ a
  unit-xor false = E.refl
  unit-xor true = E.refl

  p : ∀ v → At x (ν v) (digit (dot₀ v x xor false))
  p nothing = E.refl
  p (just v) rewrite unit-xor (dot v x) = E.trans (sound (spell v) x) (parityAt v x)
