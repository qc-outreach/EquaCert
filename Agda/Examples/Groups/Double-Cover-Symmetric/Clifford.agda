------------------------------------------------------------------------
-- Presentations of groups
--
-- An integral Clifford action detecting the central involution.
-- We use the simple roots vᵢ as a basis. Their Clifford relations are
-- vᵢ² = 1 and vᵢvⱼ + vⱼvᵢ = -1 for neighbours, 0 for distant roots.
-- This avoids choosing square roots in an orthonormal basis.
------------------------------------------------------------------------

{-# OPTIONS --cubical-compatible --safe #-}

module Examples.Groups.Double-Cover-Symmetric.Clifford where

open import Data.Nat.Base using (ℕ ; suc ; _+_)
open import Examples.Groups.Double-Cover-Symmetric.Syntactics
open import Examples.Groups.Double-Cover-Symmetric.Vectors
open import Examples.Groups.Symmetric.Syntactics as S
  using (σ-gen) renaming (Gen to Index ; _↥ to _⇑ ; _↥ᵏ_ to _⇑ᵏ_)
open import Function.Base using (id ; _∘_)
open import Notations using (₂₊ ; ₃₊)
open import Presentation.GroupLike using (word-act ; module Group-Action)
open import Relation.Binary.PropositionalEquality
  using (_≡_ ; refl ; sym ; trans ; cong ; cong₂)
open import Relation.Nullary using (¬_)
open import Word.Base using (ε ; [_]ʷ ; _•_)

private
  variable
    n : ℕ
    d : ℕ

------------------------------------------------------------------------
-- Split a vector as a + v₁ b, where a and b use the remaining roots.
-- Left multiplication by v₁ swaps the halves. Moving another root
-- past v₁ negates its action on b and, for v₂ alone, subtracts b
-- from the first half. The final unused bit allows uniform widths.

T : Index n → V n → V n
T σ-gen       (a ∷ b) = b ∷ a
T (σ-gen ⇑)   (a ∷ b) = (T σ-gen a ⊖ b) ∷ neg (T σ-gen b)
T (i ⇑ ⇑)     (a ∷ b) = T (i ⇑) a ∷ neg (T (i ⇑) b)

private
  T-neg : (i : Index n) (x : V n) → T i (neg x) ≡ neg (T i x)
  T-neg σ-gen (a ∷ b) = refl
  T-neg (σ-gen ⇑) (a ∷ b) =
    cong₂ _∷_ (trans (cong (_⊖ neg b) (T-neg σ-gen a))
                      (sym (neg-⊖ (T σ-gen a) b)))
              (cong neg (T-neg σ-gen b))
  T-neg (i ⇑ ⇑) (a ∷ b) =
    cong₂ _∷_ (T-neg (i ⇑) a) (cong neg (T-neg (i ⇑) b))

  T-⊖ : (i : Index n) (x y : V n) → T i (x ⊖ y) ≡ T i x ⊖ T i y
  T-⊖ σ-gen (a ∷ b) (c ∷ d) = refl
  T-⊖ (σ-gen ⇑) (a ∷ b) (c ∷ d) =
    cong₂ _∷_ (trans (cong (_⊖ (b ⊖ d)) (T-⊖ σ-gen a c))
                      (medial (T σ-gen a) (T σ-gen c) b d))
              (trans (cong neg (T-⊖ σ-gen b d))
                     (neg-⊖ (T σ-gen b) (T σ-gen d)))
  T-⊖ (i ⇑ ⇑) (a ∷ b) (c ∷ d) =
    cong₂ _∷_ (T-⊖ (i ⇑) a c)
              (trans (cong neg (T-⊖ (i ⇑) b d))
                     (neg-⊖ (T (i ⇑) b) (T (i ⇑) d)))

  double-neg : (i : Index n) (x : V n) → neg (T i (neg x)) ≡ T i x
  double-neg i x = trans (cong neg (T-neg i x)) (neg² (T i x))

T² : (i : Index n) (x : V n) → T i (T i x) ≡ x
T² σ-gen (a ∷ b) = refl
T² (σ-gen ⇑) (a ∷ b)
  rewrite T-⊖ σ-gen (T σ-gen a) b | double-neg σ-gen (T σ-gen b)
        | T² σ-gen a | T² σ-gen b = cong (_∷ b) (cancel a (T σ-gen b))
T² (i ⇑ ⇑) (a ∷ b) = cong₂ _∷_ (T² (i ⇑) a)
  (trans (double-neg (i ⇑) (T (i ⇑) b)) (T² (i ⇑) b))

------------------------------------------------------------------------
-- Clifford relations at any offset k, starting with the first two
-- wires and shifting together. Only the first shift has an off-diagonal
-- block. All further shifts act diagonally on the two halves.

private
  first : (k n : ℕ) → Index (k + ₂₊ n)
  first k n = σ-gen ⇑ᵏ k

  second : (k n : ℕ) → Index (k + ₃₊ n)
  second k n = (σ-gen ⇑) ⇑ᵏ k

  after : (k : ℕ) → Index n → Index (k + ₂₊ n)
  after k g = (g ⇑ ⇑) ⇑ᵏ k

neighbours : (k n : ℕ) (x : V (k + ₃₊ n)) →
  let i = first k (suc n)
      j = second k n
  in T i (T j x) ≡ neg x ⊖ T j (T i x)
neighbours 0 n (a ∷ b) = cong₂ _∷_
  (sym (neg-cancel a (T σ-gen b)))
  (sym (trans (neg-swap b (neg (T σ-gen a)))
              (cong (_⊖ b) (neg² (T σ-gen a)))))
neighbours 1 n (a ∷ b)
  rewrite T-⊖ (σ-gen ⇑) (T σ-gen a) b
        | double-neg σ-gen (T (σ-gen ⇑) b)
        | double-neg (σ-gen ⇑) (T σ-gen b)
        | neighbours 0 n a | neighbours 0 n b =
  cong₂ _∷_ (slide-⊖ (neg a) (T (σ-gen ⇑) (T σ-gen a))
                             (T (σ-gen ⇑) b)) refl
neighbours (₂₊ k) n (a ∷ b)
  rewrite double-neg (first (suc k) (suc n)) (T (second (suc k) n) b)
        | double-neg (second (suc k) n) (T (first (suc k) (suc n)) b) =
  cong₂ _∷_ (neighbours (suc k) n a) (neighbours (suc k) n b)

disjoint : (k : ℕ) (g : Index n) (x : V (k + ₂₊ n)) →
  let i = first k n
      j = after k g
  in T i (T j x) ≡ neg (T j (T i x))
disjoint 0 g (a ∷ b) = cong₂ _∷_ refl (sym (neg² (T (g ⇑) a)))
disjoint 1 g (a ∷ b)
  rewrite T-⊖ (g ⇑ ⇑) (T σ-gen a) b
        | double-neg σ-gen (T (g ⇑ ⇑) b)
        | double-neg (g ⇑ ⇑) (T σ-gen b)
        | disjoint 0 g a | disjoint 0 g b =
  cong₂ _∷_ (sym (neg-⊖ (T (g ⇑ ⇑) (T σ-gen a)) (T (g ⇑ ⇑) b))) refl
disjoint {n} (₂₊ k) g (a ∷ b)
  rewrite double-neg (first (suc k) n) (T (after (suc k) g) b)
        | double-neg (after (suc k) g) (T (first (suc k) n) b) =
  cong₂ _∷_ (disjoint (suc k) g a) (disjoint (suc k) g b)

-- Both sides of the braid act as -vᵢ - vⱼ.
private
  T-braid : (i j : Index n) →
    (∀ x → T i (T j x) ≡ neg x ⊖ T j (T i x)) →
    ∀ x → T i (T j (T i x)) ≡ T j (T i (T j x))
  T-braid i j p x
    rewrite p (T i x) | p x
          | T-⊖ j (neg x) (T j (T i x)) | T-neg j x
          | T² i x | T² j (T i x) = neg-swap (T i x) (T j x)

------------------------------------------------------------------------
-- Soundness. An embedding f keeps track of the wires below a rule.
-- Scalars act by negation at every offset.

private
  read : (Index n → Index d) → Gen n → V d → V d
  read f z-gen = neg
  read f t-gen = T (f σ-gen)
  read f (g ↥) = read (f ∘ _⇑) g

  read-lift : (f : Index n → Index d) (g : Index n) →
              read f (liftᵍ g) ≡ T (f g)
  read-lift f σ-gen = refl
  read-lift f (g ⇑) = read-lift (f ∘ _⇑) g

  run : (Index n → Index d) → Circuit n → V d → V d
  run f = word-act (read f)

  run-↑ : (f : Index (suc n) → Index d) (w : Circuit n) →
          run f (w ↑) ≡ run (f ∘ _⇑) w
  run-↑ f [ g ]ʷ  = refl
  run-↑ f ε       = refl
  run-↑ f (u • v) rewrite run-↑ f u | run-↑ f v = refl

  Valid : Circuit n → Circuit n → (Index n → Index d) → Set
  Valid u v f = ∀ x → run f u x ≡ run f v x

  -- Shift before or after k shifts. Quantifying over the predicate
  -- avoids transporting vectors along k + suc n ≡ suc (k + n).
  shift-first : (k : ℕ) (P : ∀ {d} → (Index n → Index d) → Set) →
    P (_⇑ᵏ suc k) → P (λ g → (g ⇑) ⇑ᵏ k)
  shift-first 0 P p = p
  shift-first (suc k) P p = shift-first k (λ f → P (_⇑ ∘ f)) p

  sound-ax : ∀ {w v} → n VRel, w === v →
             (k : ℕ) → Valid w v (_⇑ᵏ k)
  sound-ax (srel order) k = T² (first k _)
  sound-ax (srel (yang-baxter {n})) k =
    T-braid (first k (suc n)) (second k n) (neighbours k n)
  sound-ax (srel z²) k = neg²
  sound-ax (srel central) k x = sym (T-neg (first k _) x)
  sound-ax z↑=z k x = refl
  sound-ax (comm₂ g) k x
    rewrite read-lift (λ i → (i ⇑ ⇑) ⇑ᵏ k) g =
    sym (trans (cong neg (disjoint k g x)) (neg² _))
  sound-ax (cong↑ {w = w} {v} p) k
    rewrite run-↑ (_⇑ᵏ k) w | run-↑ (_⇑ᵏ k) v =
    shift-first k (Valid w v) (sound-ax p (suc k))

act : Circuit n → V n → V n
act = run id

module _ {n : ℕ} where
  open Group-Action (V n) (Gen n) (n VRel,_===_) grouplike
                    (read id) (λ p → sound-ax p 0) public using (act-cong)

  z≉ε : ¬ Theory._≈_ n z ε
  z≉ε p = neg-ones≢ones n (act-cong z ε (ones n) p)
