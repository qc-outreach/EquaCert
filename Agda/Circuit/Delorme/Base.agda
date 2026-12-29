{-# OPTIONS --safe --cubical-compatible #-}

-- The zero-control word argument for Delorme §3.2.4.
-- Convert to scalar-Z-X-Z, then inspect only the fibre over identity.
-- This avoids a uniqueness assumption on Euler parameters at the poles.
open import Algebra.Bundles using (Monoid)
open import Level using (0ℓ)

module Circuit.Delorme.Base (A : Monoid 0ℓ 0ℓ)
  (neg half : Monoid.Carrier A → Monoid.Carrier A) (π : Monoid.Carrier A) where

open import Circuit.Delorme.Language A neg half π
open import Data.Product.Base using (_×_ ; _,_ ; ∃)
open import Word.Base using (WRel)
open import Relation.Binary.PropositionalEquality using (_≡_)

-- The Euler map is fixed independently of derivability. The tuple lists
-- the scalar and three rotation parameters, in chronological order.
module WithEuler (Euler : Angle → Angle → Angle → Angle × Angle × Angle × Angle) where

  data Laws : WRel Gate where
    p₀ : Laws (P zeroθ) ε
    z₀ : Laws (Z zeroθ) ε
    x₀ : Laws (X zeroθ) ε
    p+ : ∀ a b → Laws (P a • P b) (P (a +θ b))
    z+ : ∀ a b → Laws (Z a • Z b) (Z (a +θ b))
    x+ : ∀ a b → Laws (X a • X b) (X (a +θ b))
    pθ : ∀ {a b} → a ≈θ b → Laws (P a) (P b)
    zθ : ∀ {a b} → a ≈θ b → Laws (Z a) (Z b)
    xθ : ∀ {a b} → a ≈θ b → Laws (X a) (X b)
    central : ∀ g s → Laws ([ g ]ʷ • P s) (P s • [ g ]ʷ)
    -- R has a half-angle scalar. In particular it need not have the same
    -- period as X and is deliberately absent from the rename rules above.
    expand : ∀ a → Laws (R a) (P (neg (half a)) • X a)
    euler : ∀ t a b {h i j k} → Euler t a b ≡ (h , i , j , k)
          → Laws (X t • Z a • X b) (zxz h i j k)

  open import Presentation.Base Laws public
  private variable
    u v w r : W

  record Model (_≃_ : W → W → Set) : Set where
    field
      inverseʳ : ∀ a → (a +θ neg a) ≈θ zeroθ
      sound : ∀ {u v} → u ≈ v → u ≃ v
      transitive : ∀ {u v w} → u ≃ v → v ≃ w → u ≃ w
      right-cong : ∀ {u v} → u ≃ v → ∀ w → (u • w) ≃ (v • w)
      detect : ∀ s a b c → zxz s a b c ≃ ε →
               (s ≈θ zeroθ) × (b ≈θ zeroθ) × ((a +θ c) ≈θ zeroθ)

  -- A certificate of reduction. No side conditions on the four labels
  -- are necessary, so all choices of a sound Euler map are allowed.
  record Form (w : W) : Set where
    constructor form
    field
      s a b c : Angle
      reduce : w ≈ zxz s a b c

  replace : u ≈ v → Form v → Form u
  replace e (form s a b c p) = form s a b c (trans e p)

  pass : ∀ g s → [ g ]ʷ • P s • w ≈ P s • [ g ]ʷ • w
  pass g s = trans (sym assoc) (trans (cong (axiom (central g s)) refl) assoc)

  -- Apply a rule to the head pair of a nonempty right-associated product.
  pair : u • v ≈ r → u • v • w ≈ r • w
  pair e = trans (sym assoc) (cong e refl)

  front : (u • v • w) • r ≈ u • v • w • r
  front = trans assoc (cong refl assoc)

  lastZ : ∀ s a b c d → zxz s a b c • Z d ≈ zxz s a b (c +θ d)
  lastZ s a b c d = trans assoc
    (cong refl (trans front (cong refl (cong refl (axiom (z+ c d))))))

  -- Inserting an X brings exactly one X-Z-X triple to the front.
  -- Reassociate to apply Euler once, then fuse both adjacent pairs.
  insertX : ∀ t s a b c → Form (X t • zxz s a b c)
  insertX t s a b c with Euler t a b in eq
  ... | h , i , j , k = form (s +θ h) i j (k +θ c)
    (trans (pass (x t) s)
      (trans (cong refl (trans (sym front)
               (trans (cong (axiom (euler t a b eq)) refl)
                      (lastZ h i j k c))))
             (pair (axiom (p+ s h)))))

  insert : ∀ g → Form w → Form ([ g ]ʷ • w)
  insert (phase t) (form s a b c e) = form (t +θ s) a b c
    (trans (cong refl e) (pair (axiom (p+ t s))))
  insert (z t) (form s a b c e) = form s (t +θ a) b c
    (trans (cong refl e) (trans (pass (z t) s)
                               (cong refl (pair (axiom (z+ t a))))))
  insert (x t) (form s a b c e) =
    replace (cong refl e) (insertX t s a b c)
  insert (rx t) f =
    replace (trans (cong (axiom (expand t)) refl) assoc)
            (insert (phase (neg (half t))) (insert (x t) f))

  prepend : ∀ u → Form v → Form (u • v)
  prepend ε f = replace left-unit f
  prepend [ g ]ʷ f = insert g f
  prepend (u • v) f = replace assoc (prepend u (prepend v f))

  neutral : Form ε
  neutral = form zeroθ zeroθ zeroθ zeroθ (sym
    (trans (cong (axiom p₀) (cong (axiom z₀) (cong (axiom x₀) (axiom z₀))))
           (trans left-unit (trans left-unit left-unit))))

  normalize : ∀ u → Form u
  normalize u = replace (sym right-unit) (prepend u neutral)

  toZXZ : ∀ w → ∃ λ s → ∃ λ a → ∃ λ b → ∃ λ c → w ≈ zxz s a b c
  toZXZ w with normalize w
  ... | form s a b c p = s , a , b , c , p

  -- A right inverse for each word suffices for the reduction to identity.
  -- No equations for dagger and no assumptions about negating halves.
  Inverse : W → Set
  Inverse u = ∃ λ v → u • v ≈ ε

  reverse-product : Inverse u → Inverse v → Inverse (u • v)
  reverse-product (i , p) (j , q) = (j • i) ,
    trans assoc (trans (cong refl (trans (pair q) left-unit)) p)

  module Proof {_≃_ : W → W → Set} (M : Model _≃_) where
    open Model M

    inverse : ∀ u → Inverse u
    inverse ε = ε , left-unit
    inverse [ phase a ]ʷ = P (neg a) , trans (axiom (p+ a (neg a)))
      (trans (axiom (pθ (inverseʳ a))) (axiom p₀))
    inverse [ z a ]ʷ = Z (neg a) , trans (axiom (z+ a (neg a)))
      (trans (axiom (zθ (inverseʳ a))) (axiom z₀))
    inverse [ x a ]ʷ = X (neg a) , trans (axiom (x+ a (neg a)))
      (trans (axiom (xθ (inverseʳ a))) (axiom x₀))
    inverse [ rx a ]ʷ with reverse-product (inverse (P (neg (half a)))) (inverse (X a))
    ... | i , p = i , trans (cong (axiom (expand a)) refl) p
    inverse (u • v) = reverse-product (inverse u) (inverse v)

    kernel : u ≃ ε → u ≈ ε
    kernel {u} e with normalize u
    ... | form s a b c p with detect s a b c (transitive (sound (sym p)) e)
    ...   | es , eb , eac =
      trans p (trans (cong (trans (axiom (pθ es)) (axiom p₀))
                      (cong refl (cong (trans (axiom (xθ eb)) (axiom x₀)) refl)))
               (trans left-unit (trans (cong refl left-unit)
                (trans (axiom (z+ a c)) (trans (axiom (zθ eac)) (axiom z₀))))))

    cancel : u • w ≈ v • w → u ≈ v
    cancel {w = w} e with inverse w
    ... | i , p = trans (sym right-unit)
      (trans (cong refl (sym p)) (trans (sym assoc)
        (trans (cong e refl) (trans assoc (trans (cong refl p) right-unit)))))

    derive : u ≃ v → u ≈ v
    derive {v = v} eq with inverse v
    ... | i , p = cancel (trans (kernel (transitive (right-cong eq i) (sound p))) (sym p))

  complete : ∀ {_≃_ : W → W → Set} → Model _≃_ → ∀ {u v} → u ≃ v → u ≈ v
  complete M = Proof.derive M
