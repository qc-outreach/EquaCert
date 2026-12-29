{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool ; false ; true)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Diagonal.Kernel (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat.Base using (suc ; zero ; _+_ ; _*_ ; _%_)
import Data.Nat.Properties as N
open import Data.Vec.Base using (_∷_)
open import Data.Maybe.Base using (nothing)
open import Data.Product.Base using (proj₂)
open import Data.Unit.Base using (⊤ ; tt)
import Relation.Binary.PropositionalEquality as E
open E using (_≡_)
open import Word.Base using (ε ; _•_ ; _^_)
open import Circuit.DyadicCNOT.Semantics κ₀ using (Bits ; _≐_)
import Circuit.DyadicCNOT.Residue κ₀ as R
open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Interpretation κ₀ aff using (⟦_⟧)
open import Circuit.DyadicCNOT.Reasoning κ₀ aff
open import Circuit.DyadicCNOT.Powers κ₀ aff
open import Circuit.DyadicCNOT.Inverse κ₀ aff using (module Inv)
open import Circuit.DyadicCNOT.Count κ₀ aff using (interchange)
open import Circuit.DyadicCNOT.Linear.Semantics κ₀ aff using (zeros)
open import Circuit.DyadicCNOT.Diagonal.Calculus κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.Cube κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.Index κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.Table κ₀ aff
private variable n m : ℕ

-- Work in the image of multiplication by 2^h in the phase group.
-- In particular, we never divide an equation by two in that group.
module Scale (h : ℕ) where
  open E
  s = scaled h
  plus : ∀ a b → s (a + b) ≡ s a R.+ s b
  plus a b = trans (cong R.res (N.*-distribʳ-+ (p₂ h) a b)) (R.sum (a * p₂ h) (b * p₂ h))

  double : ∀ a → scaled (suc h) a ≡ s (a + a)
  double a = cong R.res (trans (N.*-distribˡ-+ a (p₂ h) (p₂ h))
                            (sym (N.*-distribʳ-+ (p₂ h) a a)))

  sum : ∀ a b c d → s a ≡ s c → s b ≡ s d → s (a + b) ≡ s (c + d)
  sum a b c d p q = trans (plus a b) (trans (cong₂ R._+_ p q) (sym (plus c d)))

  cancel : ∀ a b c d → s a ≡ s c → s (a + b) ≡ s (c + d) → s b ≡ s d
  cancel a b c d p q = R.+-cancelˡ (s c) (s b) (s d)
    (trans (cong (R._+ s b) (sym p)) (trans (sym (plus a b)) (trans q (plus c d))))

  -- The two evaluations with first bit 0 and 1 yield doubled
  -- equality on the right subtree.
  twice : ∀ a b c d → s (a + b) ≡ s (c + d) → s (a + d) ≡ s (c + b) →
          scaled (suc h) b ≡ scaled (suc h) d
  twice a b c d p q = trans (double b) (trans
    (cancel (a + c) (b + b) (c + a) (d + d) (cong s (N.+-comm a c))
      (trans (cong s (interchange a c b b))
      (trans (sum (a + b) (c + b) (c + d) (a + d) p (sym q))
             (cong s (interchange c d a d))))) (sym (double d)))

  cross : ∀ a b c d → s (a + b) ≡ s (c + d) → scaled (suc h) b ≡ scaled (suc h) d →
          s (a + d) ≡ s (c + b)
  cross a b c d p q = cancel b (a + d) b (c + b) refl
    (trans (cong s (trans (sym (N.+-assoc b a d)) (cong (_+ d) (N.+-comm b a))))
    (trans (sum (a + b) d (c + d) d p refl)
    (trans (cong s (N.+-assoc c d d))
    (trans (sum c (d + d) c (b + b) refl (trans (sym (double d)) (trans (sym q) (double b))))
           (cong s (trans (sym (N.+-assoc c b b)) (trans (cong (_+ b) (N.+-comm c b))
                                                          (N.+-assoc b c b))))))))

  -- Remove the even counts from the evaluation at (true ∷ x)
  -- using equality of the two totals.
  exchange : (a b c d : Tree m) (x : Bits m) →
             s (odd a x + even b x) ≡ s (odd c x + even d x) → s (total b) ≡ s (total d) →
             s (odd a x + odd d x) ≡ s (odd c x + odd b x)
  exchange {m} a b c d x p q = cancel (total b) (A + D) (total d) (C + B) q
    (trans (cong s (expand b A D))
    (trans (sum (A + even b x) (B + D) (C + even d x) (D + B) p (cong s (N.+-comm B D)))
           (cong s (sym (expand d C B)))))
    where
    A = odd a x
    B = odd b x
    C = odd c x
    D = odd d x
    expand : (u : Tree m) (v w : ℕ) →
             total u + (v + w) ≡ (v + even u x) + (odd u x + w)
    expand u v w = trans (cong (_+ (v + w)) (sym (partition u x)))
      (trans (interchange (even u x) (odd u x) v w)
             (cong (_+ (odd u x + w)) (N.+-comm (even u x) v)))

-- The empty mask contributes only when some earlier wire was selected.
Constant : ℕ → ℕ → ℕ → Set
Constant zero a b = ⊤
Constant (suc h) a b = scaled h a ≡ scaled h b

low-constant : ∀ h (a b c d : Tree m) → Constant h (total a + total b) (total c + total d) →
               scaled h (total b) ≡ scaled h (total d) → Constant h (total (a ⊕ d)) (total (c ⊕ b))
low-constant zero a b c d p q = tt
low-constant (suc h) a b c d p q rewrite total-⊕ a d | total-⊕ c b =
  Scale.cross h (total a) (total b) (total c) (total d) p q

-- Upper columns correspond to the product of the two generators,
-- lower columns to the generator with first mask bit false.
module Proof (n : ℕ) where
  open Width n
  open Algebra n
  open Pow n
  open Product n

  base : ∀ h (w : Circuit n) a b → w ^ order h ≈ ε → Constant h a b → w ^ a ≈ w ^ b
  base zero w a b p _ = trans (pow-cong a p) (trans (pow-ε a) (sym (trans (pow-cong b p) (pow-ε b))))
  base (suc h) w a b p eq = trans (pow-mod-by w (order (suc h)) p a)
    (trans (refl' (E.cong (w ^_) (faithful h a b eq))) (sym (pow-mod-by w (order (suc h)) p b)))

  solve : ∀ {A B C D B′ D′} → Diag A → Diag D → A • D ≈ C • B → B • B′ ≈ D • D′ →
          Diag C → A • B′ ≈ C • D′
  solve {A} {B} {C} {D} {B′} {D′} a d low-eq high-eq c = Inv.•-cancelˡ n {g = D}
    (begin
      D • A • B′   ≈⟨ sym assoc ⟩
      (D • A) • B′ ≈⟨ front _ (comm d a) ⟩
      (A • D) • B′ ≈⟨ front _ low-eq ⟩
      (C • B) • B′ ≈⟨ assoc ⟩
      C • B • B′   ≈⟨ back _ high-eq ⟩
      C • D • D′   ≈⟨ sym assoc ⟩
      (C • D) • D′ ≈⟨ front _ (comm c d) ⟩
      (D • C) • D′ ≈⟨ assoc ⟩
      D • C • D′   ∎)

  kernel : ∀ m h (f : F m n) → fieldD f → Good h f → (a b : Tree m) →
           Constant h (total a) (total b) →
           (∀ x → scaled h (odd a x) ≡ scaled h (odd b x)) → render f a ≈ render f b
  kernel zero h f u p (leaf a) (leaf b) q r = base h (f nothing) a b (p nothing) q
  kernel (suc m) h f u p (node a b) (node c d) q r =
    solve (renderD (lo f) (loD u) a) (renderD (lo f) (loD u) d)
      (trans (sym (render-⊕ (lo f) (loD u) a d)) (trans
       (kernel m h (lo f) (loD u) (low h f p) (a ⊕ d) (c ⊕ b)
          (low-constant h a b c d q totals) lower)
       (render-⊕ (lo f) (loD u) c b)))
      (trans (sym (spread b)) (trans
       (kernel m (suc h) (hi f) (hiD u) (upper h f u p) b d totals higher) (spread d)))
      (renderD (lo f) (loD u) c)
    where
    open Scale h
    spread = render-• (lo f) (right f) (loD u) (rightD u)
    at-zero : (a b : Tree m) → odd a zeros + even b zeros ≡ total b
    at-zero a b rewrite zero-odd a = E.trans (E.sym (N.+-identityʳ (even b zeros)))
      (E.trans (E.cong (even b zeros +_) (E.sym (zero-odd b))) (partition b zeros))
    totals : s (total b) ≡ s (total d)
    totals = E.trans (E.cong s (E.sym (at-zero a b)))
             (E.trans (r (true ∷ zeros)) (E.cong s (at-zero c d)))
    mixed : ∀ x → s (odd a x + odd d x) ≡ s (odd c x + odd b x)
    mixed x = exchange a b c d x (r (true ∷ x)) totals
    lower : ∀ x → s (odd (a ⊕ d) x) ≡ s (odd (c ⊕ b) x)
    lower x rewrite val-⊕ a d false x | val-⊕ c b false x = mixed x
    higher : ∀ x → scaled (suc h) (odd b x) ≡ scaled (suc h) (odd d x)
    higher x = twice (odd a x) (odd b x) (odd c x) (odd d x) (r (false ∷ x)) (mixed x)

diagonal-complete : (a b : PE n) → ⟦ prod a ⟧ ≐ ⟦ prod b ⟧ → n ⊢ prod a ≈ prod b
diagonal-complete {n} a b eq = trans (sym (render-prod a)) (trans
  (Proof.kernel n n 0 ν νD initial (table a) (table b) tt match) (render-prod b))
  where
  open Width n
  open Product n
  match : ∀ x → scaled 0 (odd (table a) x) ≡ scaled 0 (odd (table b) x)
  match x rewrite N.*-identityʳ (odd (table a) x) | N.*-identityʳ (odd (table b) x) =
    E.cong proj₂ (E.trans (E.sym (read-prod a x)) (E.trans (eq x) (read-prod b x)))
