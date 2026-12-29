{-# OPTIONS --safe --cubical-compatible #-}
open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ)
module Circuit.DyadicCNOT.Diagonal.Cutoff (κ₀ : ℕ) (aff : Bool) where

open import Data.Nat.Base using (suc ; zero ; _∸_ ; _≤_ ; s≤s ; z≤n ; _+_)
import Data.Nat.Properties as N
import Relation.Binary.PropositionalEquality as E
open import Word.Base using ([_]ʷ ; ε ; _•_ ; _^_)
open import Notations using (₁₊ ; ₂₊ ; ₃₊)
open import Circuit.DyadicCNOT.Syntactics κ₀ aff
open import Circuit.DyadicCNOT.Reasoning κ₀ aff
open import Circuit.DyadicCNOT.Powers κ₀ aff
open import Circuit.DyadicCNOT.Inverse κ₀ aff
open import Circuit.DyadicCNOT.Linear.Base κ₀ aff using (NZ ; e₀ ; sw ; cx ; LGen ; swap ; cnot ; ι ; _⋆_)
open import Circuit.DyadicCNOT.Diagonal.Calculus κ₀ aff
open import Circuit.DyadicCNOT.Diagonal.Phase κ₀ aff using (ι-invol)
open import Circuit.DyadicCNOT.Diagonal.Cube κ₀ aff
open import Relation.Nullary using (yes ; no)
private variable n m : ℕ

-- Every statement below is on the existing wires. W contains all nonzero
-- parities of the given support. High supports are reduced by splitting
-- off the first two selected wires, with no side condition on semantics.
W : NZ n → Circuit n
W s = cube s Pz

module Move (n : ℕ) where
  open Width n

  carry : (s : NZ m) (f g : NZ m → Circuit n) (y : Circuit n) →
       (∀ v → y • f v ≈ g v • y) → y • cube s f ≈ cube s g • y
  carry e₀ f g y p = p e₀
  carry (sw s) f g y p = carry s (λ v → f (sw v)) (λ v → g (sw v)) y (λ v → p (sw v))
  carry (cx s) f g y p = slide (p e₀) (slide
       (carry s (λ v → f (sw v)) (λ v → g (sw v)) y (λ v → p (sw v)))
       (carry s (λ v → f (cx v)) (λ v → g (cx v)) y (λ v → p (cx v))))

  phase : (y : LGen n) (v : NZ n) → [ ι y ]ʷ • Pz v ≈ Pz (v ⋆ y) • [ ι y ]ʷ
  phase y v = Involution.conj→ (ι-invol y) (Pz-conj y v)

  transport : ∀ {a b} (y : Circuit n) → y • a ≈ b • y → a ≈ ε → b ≈ ε
  transport y e p = Inv.•-cancelʳ n (trans (sym e) (trans (back y p) slide-ε))

  expand : (s : NZ m) (f : NZ m → Circuit n) → (cube s f) ↑ E.≡ cube s (λ v → f v ↑)
  expand e₀ f = E.refl
  expand (sw s) f = expand s (λ v → f (sw v))
  expand (cx s) f = E.cong₂ _•_ E.refl (E.cong₂ _•_
      (expand s (λ v → f (sw v))) (expand s (λ v → f (cx v))))

upW : (s : NZ (₁₊ n)) → (₂₊ n) ⊢ W (sw s) ≈ W s ↑
upW {n} s = trans (Fold.congr (₂₊ n) s (λ v → Pz (sw v)) (λ v → Pz v ↑) (λ v → sym (Pz-↑ v)))
                   (refl' (E.sym (Move.expand (₁₊ n) s Pz)))
  where open Width (₂₊ n)

module Two {m : ℕ} (s : NZ (₁₊ m)) where
  private
    N₀ : ℕ
    N₀ = ₃₊ m
  open Width N₀
  open Move N₀
  open Algebra N₀

  D A B C : Circuit N₀
  D = cube s (λ v → Pz (sw (sw v)))
  A = cube s (λ v → Pz (cx (sw v)))
  B = cube s (λ v → Pz (sw (cx v)))
  C = cube s (λ v → Pz (cx (cx v)))

  E₁ E₂ E₃ : Circuit N₀
  E₁ = Pz e₀
  E₂ = Pz (sw e₀)
  E₃ = Pz (cx e₀)

  -- Omit wire 0, omit wire 1, or identify them by a CNOT.
  omit₀ : (₂₊ m) ⊢ W (cx s) ≈ ε → W (sw (cx s)) ≈ ε
  omit₀ p = trans (upW (cx s)) (lift p)

  omit₁ : (₂₊ m) ⊢ W (cx s) ≈ ε → W (cx (sw s)) ≈ ε
  omit₁ p = transport SWAP (slide (phase swap (sw e₀)) (slide
      (carry s (λ v → Pz (sw (sw v))) (λ v → Pz (sw (sw v))) SWAP (λ v → phase swap (sw (sw v))))
      (carry s (λ v → Pz (sw (cx v))) (λ v → Pz (cx (sw v))) SWAP (λ v → phase swap (sw (cx v))))))
      (omit₀ p)

  diagonal : (₂₊ m) ⊢ W (cx s) ≈ ε → E₃ • D • C ≈ ε
  diagonal p = transport CNOT (slide (phase cnot e₀) (slide
      (carry s (λ v → Pz (sw (sw v))) (λ v → Pz (sw (sw v))) CNOT (λ v → phase cnot (sw (sw v))))
      (carry s (λ v → Pz (cx (sw v))) (λ v → Pz (cx (cx v))) CNOT (λ v → phase cnot (cx (sw v))))))
      (omit₁ p)

  private
    d = diags s (λ v → Pz (sw (sw v))) λ v → atom (sw (sw v))
    a = diags s (λ v → Pz (cx (sw v))) λ v → atom (cx (sw v))
    q = atom {n = N₀} (cx e₀)

  both : (₂₊ m) ⊢ W (cx s) ≈ ε → (₁₊ m) ⊢ W s • W s ≈ ε → W (cx (cx s)) ≈ ε
  both p sq = begin
    E₁ • (E₂ • D • B) • E₃ • A • C   ≈⟨ back E₁ (front _ (omit₀ p)) ⟩
    E₁ • ε • E₃ • A • C              ≈⟨ back E₁ left-unit ⟩
    E₁ • E₃ • A • C                  ≈⟨ back _ (trans (sym assoc) (trans (front _ (comm q a)) assoc)) ⟩
    E₁ • A • E₃ • C                  ≈⟨ sym assoc ⟩
    (E₁ • A) • E₃ • C                ≈⟨ sym (Involution.cancelˡ dd _) ⟩
    D • D • ((E₁ • A) • E₃ • C)      ≈⟨ sym assoc ⟩
    (D • D) • ((E₁ • A) • E₃ • C)    ≈⟨ shuffle D _ d (pair (atom e₀) a) ⟩
    (D • E₁ • A) • D • E₃ • C        ≈⟨ cong da dc ⟩
    ε • ε                             ≈⟨ left-unit ⟩
    ε ∎
    where
    up : (₂₊ m) ⊢ W (sw s) • W (sw s) ≈ ε
    up = Width.trans (Width.cong (upW s) (upW s)) (lift sq)
    dd : D • D ≈ ε
    dd = trans (cong (upW (sw s)) (upW (sw s))) (lift up)
    da : D • E₁ • A ≈ ε
    da = trans (sym assoc) (trans (front _ (comm d (atom e₀))) (trans assoc (omit₁ p)))
    dc : D • E₃ • C ≈ ε
    dc = trans (sym assoc) (trans (front _ (comm d q)) (trans assoc (diagonal p)))

unit-bound : ∀ i → suc level ≤ i → bound i E.≡ 1
unit-bound i le = E.cong p₂ (N.m≤n⇒m∸n≡0 le)

twice : (s : NZ n) → level ≤ weight s → n ⊢ W s ^ bound (weight s) ≈ ε → n ⊢ W s • W s ≈ ε
twice {n} s le p with weight s N.≟ level
... | yes eq = trans (refl' (E.cong (W s ^_) (E.sym step))) p
  where
  open Width n
  step : bound (weight s) E.≡ 2
  step = E.trans (E.cong bound eq) (E.cong p₂ (N.m+n∸n≡m 1 level))
... | no neq = trans (cong e e) left-unit
  where
  open Width n
  e : W s ≈ ε
  e = trans (refl' (E.cong (W s ^_) (E.sym (unit-bound (weight s) (N.≤∧≢⇒< le (λ r → neq (E.sym r))))))) p

-- Induct by width. In the 11 case, the two lower levels need,
-- respectively, the identity and its square.
mutual
  high : (s : NZ n) → suc level ≤ weight s → n ⊢ W s ≈ ε
  high {n} s p with weight s N.≟ suc level
  ... | yes eq = Width.trans (Width.refl' n (E.cong (W s ^_) (E.sym (unit-bound (weight s) p))))
                (small s (N.≤-reflexive eq))
  ... | no neq = more s (N.≤∧≢⇒< p (λ e → neq (E.sym e)))

  more : (s : NZ n) → suc (suc level) ≤ weight s → n ⊢ W s ≈ ε
  more e₀ (s≤s ())
  more (sw s) p = Width.trans (upW s) (lift (more s p))
  more (cx e₀) (s≤s (s≤s ()))
  more (cx (sw s)) (s≤s p) = Two.omit₁ s (high (cx s) (N.m≤n⇒m≤1+n p))
  more (cx (cx s)) (s≤s (s≤s p)) = Two.both s (high (cx s) (s≤s p)) (twice s p (all-orders s))

  all-orders : (s : NZ n) → n ⊢ W s ^ bound (weight s) ≈ ε
  all-orders {n} s with weight s N.≤? suc level
  ... | yes le = small s le
  ... | no gt = Width.trans (Width.refl' n (E.cong (W s ^_) (unit-bound (weight s) (N.≰⇒≥ gt)))) (high s (N.≰⇒≥ gt))
