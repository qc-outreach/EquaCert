{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Diagonal.Cube (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat.Base using (suc ; zero ; _∸_ ; _≤_ ; s≤s ; z≤n ; _+_)
import Data.Nat.Properties as N
open import Relation.Nullary using (yes ; no)
import Relation.Binary.PropositionalEquality as E
open import Word.Base using (ε ; _•_ ; _^_)
open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Reasoning κ₀ aff
open import Circuit.DyadicCNOT.Powers κ₀ aff
open import Circuit.DyadicCNOT.Count κ₀ aff using (nonempty ; bounded)
open import Circuit.DyadicCNOT.Linear.Base κ₀ aff using (NZ ; e₀ ; sw ; cx)
open import Circuit.DyadicCNOT.Diagonal.Calculus κ₀ aff
private variable n m : ℕ

-- Every term in this fragment commutes with every other term. The
-- evidence is syntactic, and its consequences are ordinary derivations.
data Diag {n : ℕ} : Circuit n → Set where
  id : Diag ε
  atom : (s : NZ n) → Diag (Pz s)
  pair : ∀ {a b} → Diag a → Diag b → Diag (a • b)

diag-power : ∀ {u : Circuit n} → Diag u → (i : ℕ) → Diag (u ^ i)
diag-power a zero = id
diag-power a (suc zero) = a
diag-power a (suc (suc i)) = pair a (diag-power a (suc i))

module Algebra (n : ℕ) where
  open Width n
  open Pow n

  one : ∀ s {a} → Diag a → Pz s • a ≈ a • Pz s
  one s id = slide-ε
  one s (atom t) = Pz-comm s t
  one s (pair a b) = slide (one s a) (one s b)

  comm : ∀ {a b} → Diag a → Diag b → a • b ≈ b • a
  comm id b = sym slide-ε
  comm (atom s) b = one s b
  comm (pair a c) b = sym (slide (sym (comm a b)) (sym (comm c b)))

  shuffle : ∀ {b c} (a d : Circuit n) → Diag b → Diag c → (a • b) • (c • d) ≈ (a • c) • (b • d)
  shuffle a d b c = trans assoc (trans (back a (trans (sym assoc) (trans (front d (comm b c)) assoc))) (sym assoc))

  period : ∀ {a} → Diag a → a ^ M ≈ ε
  period id = pow-ε M
  period (atom s) = Pz-order s
  period (pair a b) = trans (pow-• M (comm a b)) (trans (cong (period a) (period b)) left-unit)

diags : (s : NZ m) (f : NZ m → Circuit n) → (∀ v → Diag (f v)) → Diag (cube s f)
diags e₀ f p = p e₀
diags (sw s) f p = diags s (λ v → f (sw v)) λ v → p (sw v)
diags (cx s) f p = pair (p e₀) (pair (diags s (λ v → f (sw v)) λ v → p (sw v))
                                     (diags s (λ v → f (cx v)) λ v → p (cx v)))

properD : (s : NZ m) (f : NZ m → Circuit n) → (∀ v → Diag (f v)) → Diag (proper s f)
properD e₀ f p = id
properD (sw s) f p = properD s (λ v → f (sw v)) λ v → p (sw v)
properD (cx s) f p = pair (p e₀) (pair (diags s (λ v → f (sw v)) λ v → p (sw v))
                                       (properD s (λ v → f (cx v)) λ v → p (cx v)))

module Fold (n : ℕ) where
  open Width n
  open Pow n
  open Algebra n
  congr : (s : NZ m) (f g : NZ m → Circuit n) → (∀ v → f v ≈ g v) → cube s f ≈ cube s g
  congr e₀ f g p = p e₀
  congr (sw s) f g p = congr s (λ v → f (sw v)) (λ v → g (sw v)) (λ v → p (sw v))
  congr (cx s) f g p = cong (p e₀) (cong
    (congr s (λ v → f (sw v)) (λ v → g (sw v)) (λ v → p (sw v)))
    (congr s (λ v → f (cx v)) (λ v → g (cx v)) (λ v → p (cx v))))

  expose : (s : NZ m) (f : NZ m → Circuit n) → cube s f ≈ proper s f • f s
  expose e₀ f = sym left-unit
  expose (sw s) f = expose s (λ v → f (sw v))
  expose (cx s) f = trans (back _ (trans (back _ (expose s (λ v → f (cx v)))) (sym assoc))) (sym assoc)

  distribute : (s : NZ m) (f g : NZ m → Circuit n) → (∀ v → Diag (f v)) → (∀ v → Diag (g v)) →
    cube s (λ v → f v • g v) ≈ cube s f • cube s g
  distribute e₀ f g p q = refl
  distribute (sw s) f g p q = distribute s (λ v → f (sw v)) (λ v → g (sw v)) (λ v → p (sw v)) (λ v → q (sw v))
  distribute (cx s) f g p q =
    trans (back _ (trans (cong
      (distribute s (λ v → f (sw v)) (λ v → g (sw v)) (λ v → p (sw v)) (λ v → q (sw v)))
      (distribute s (λ v → f (cx v)) (λ v → g (cx v)) (λ v → p (cx v)) (λ v → q (cx v))))
      (shuffle _ _ (diags s (λ v → g (sw v)) (λ v → q (sw v))) (diags s (λ v → f (cx v)) (λ v → p (cx v))))))
      (shuffle _ _ (q e₀) (pair (diags s (λ v → f (sw v)) (λ v → p (sw v)))
                                (diags s (λ v → f (cx v)) (λ v → p (cx v)))))

  cube-power : (s : NZ m) (f : NZ m → Circuit n) → (∀ v → Diag (f v)) →
     ∀ i → cube s (λ v → f v ^ i) ≈ cube s f ^ i
  cube-power e₀ f p i = refl
  cube-power (sw s) f p i = cube-power s (λ v → f (sw v)) (λ v → p (sw v)) i
  cube-power (cx s) f p i = trans
    (back _ (trans (cong (cube-power s (λ v → f (sw v)) (λ v → p (sw v)) i)
                         (cube-power s (λ v → f (cx v)) (λ v → p (cx v)) i))
                   (sym (pow-• i (comm l r)))))
    (sym (pow-• i (comm (p e₀) (pair l r))))
    where
    l = diags s (λ v → f (sw v)) λ v → p (sw v)
    r = diags s (λ v → f (cx v)) λ v → p (cx v)

  sub-power : (s : NZ m) (f g : NZ m → Circuit n) → (∀ v → f v ≈ g v) → (∀ v → Diag (g v)) →
     ∀ i → proper s (λ v → f v ^ i) ≈ proper s g ^ i
  sub-power e₀ f g p q i = sym (pow-ε i)
  sub-power (sw s) f g p q i = sub-power s (λ v → f (sw v)) (λ v → g (sw v))
    (λ v → p (sw v)) (λ v → q (sw v)) i
  sub-power (cx s) f g p q i = trans
    (cong (pow-cong i (p e₀))
      (trans (cong
        (trans (congr s (λ v → f (sw v) ^ i) (λ v → g (sw v) ^ i) (λ v → pow-cong i (p (sw v))))
               (cube-power s (λ v → g (sw v)) (λ v → q (sw v)) i))
        (sub-power s (λ v → f (cx v)) (λ v → g (cx v)) (λ v → p (cx v)) (λ v → q (cx v)) i))
        (sym (pow-• i (comm l r)))))
    (sym (pow-• i (comm (q e₀) (pair l r))))
    where
    l = diags s (λ v → g (sw v)) λ v → q (sw v)
    r = properD s (λ v → g (cx v)) λ v → q (cx v)

-- Use the layer order in the axiom itself. All exchanges required for
-- the recursive cube calculation follow from the binary phase calculus.
open import Circuit.DyadicCNOT.Layers κ₀ aff using (module Arrange)

layer-order : (s : NZ n) (q : ℕ) →
   n ⊢ layers s (λ v → parity v ^ q) ≈ proper s (λ v → parity v ^ q)
layer-order {n} s q = Arrange.reorder n (λ v → parity v ^ q)
   _≈_ refl sym trans cong assoc left-unit right-unit exchange s
  where
  open Width n
  exchange : ∀ a b → parity a ^ q • parity b ^ q ≈ parity b ^ q • parity a ^ q
  exchange a b = Pow.pow-comm₂ n q q
    (trans (sym (cong (spell a) (spell b))) (trans (Pz-comm a b) (cong (spell b) (spell a))))

-- Figure 3 implies the all-parities identity. The singleton case uses
-- only F₁, transported by the computation of that parity.
small : (s : NZ n) → weight s ≤ suc level → n ⊢ cube s Pz ^ bound (weight s) ≈ ε
small {n} s hi with weight s N.≟ 1
... | yes eq = single s eq Pz atom
  where
  single : ∀ {m} (t : NZ m) → weight t E.≡ 1 → (f : NZ m → Circuit n) →
       (∀ v → Diag (f v)) → n ⊢ cube t f ^ bound (weight t) ≈ ε
  single e₀ e f p = Algebra.period n (p e₀)
  single (sw v) e f p = single v e (λ u → f (sw u)) λ u → p (sw u)
  single (cx v) e f p = impossible (nonempty v) (N.suc-injective e)
    where
    impossible : ∀ {i} {A : Set} → 1 ≤ i → i E.≡ 0 → A
    impossible (s≤s p) ()
... | no neq =
  trans (pow-cong d (expose s Pz))
  (trans (pow-• d (comm pr (atom s)))
  (trans (back _ (trans (pow-cong d (spell s)) (trans (ax (Fᵣ s lo hi))
      (trans (layer-order s q) (sub-power s parity Pz (λ t → sym (spell t)) atom q)))))
  (trans (sym (pow-+ (proper s Pz) d q))
  (trans (refl' (E.cong (proper s Pz ^_) add)) (period pr)))))
  where
  open Width n
  open Pow n
  open Algebra n
  open Fold n
  pr = properD s Pz atom
  d = bound (weight s)
  q = M ∸ d
  lo = N.≤∧≢⇒< (nonempty s) (λ e → neq (E.sym e))
  add = E.trans (N.+-comm d q) (N.m∸n+n≡m (bounded (weight s) (nonempty s)))
