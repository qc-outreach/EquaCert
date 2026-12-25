{-# OPTIONS --safe #-}
module Typed.CNOT.Rules where

open import Typed.CNOT.Affine public hiding (refl)
import Typed.Diagram as D

-- n incoming wires are kept unchanged. r i is the CNOT with its
-- control on retained wire i and its target on the indicated live wire.
-- The other gates do not touch the retained wires.
data Gate (n : ℕ) : ℕ → ℕ → Set where
  start : Gate n 0 1
  end : Gate n 1 0
  cn : Gate n 2 2
  read : Fin n → Gate n 1 1
  -- Routing with four bundles A,B,C,D -> A,C,B,D
  exchange : (a b : ℕ) → Gate n (a + b) (b + a)
  route : (a b c d : ℕ) → Gate n ((a + b) + (c + d)) ((a + c) + (b + d))

module W (n : ℕ) where
  open D (Gate n) public
  p : Circuit 0 1
  t : Circuit 1 0
  c s : Circuit 2 2
  p = box start
  t = box end
  c = box cn
  h : ∀ a b d e → Circuit ((a + b) + (d + e)) ((a + d) + (b + e))
  h a b d e = box (route a b d e)
  s = h 0 1 1 0
  w : Circuit 1 1
  w = id
  x : Circuit 1 1
  x = p ⊗ w ▷ c ▷ t ⊗ w
  o : Circuit 0 1
  o = p ▷ x
  u : Circuit 1 0
  u = x ▷ t
  z : Circuit 0 0
  z = p ▷ x ▷ t
  flip : Fin n → Circuit 1 1
  flip i = box (read i)

  -- Uniform parallel repetition with outputs (or inputs) grouped
  -- by port instead of alternating. This is just wiring.
  dup : (b : Circuit 1 2) → (a : ℕ) → Circuit a (a + a)
  dup b zero = id
  dup b (suc j) = b ⊗ dup b j ▷ h 1 1 j j
  join : (b : Circuit 2 1) → (a : ℕ) → Circuit (a + a) a
  join b zero = id
  join b (suc j) = h 1 j 1 j ▷ b ⊗ join b j
  d : Circuit 1 2
  d = w ⊗ o ▷ c
  e : Circuit 2 1
  e = c ▷ w ⊗ u
  Δ = dup d
  ∇ = join e
  β : ∀ a b → Circuit (a + b) (b + a)
  β a b = box (exchange a b)

  -- A, B and L are the three pairwise CNOTs on three wires.
  L R M : Circuit 3 3
  L = c ⊗ w
  R = w ⊗ c
  M = w ⊗ s ▷ L ▷ w ⊗ s

  -- Four wires in the order (source 1, source 2, copy 1, copy 2).
  a b f g q : Circuit 4 4
  a = c ⊗ id {2}
  b = id {2} ⊗ c
  f = h 1 1 1 1 ▷ c ⊗ id {2} ▷ h 1 1 1 1
  g = h 1 1 1 1 ▷ id {2} ⊗ c ▷ h 1 1 1 1
  q = id {2} ⊗ s ▷ f ▷ id {2} ⊗ s

  data Rule₀ : Rule where
    -- Cockett, Comfort, Srinivasan, page 259. Gates run left to right.
    one : Rule₀ (c ▷ (s ▷ c ▷ s) ▷ c) s
    two : Rule₀ (c ▷ c) id
    three : Rule₀ (L ▷ M) (M ▷ L)
    fourP : Rule₀ (p ⊗ w ▷ c) (p ⊗ x)
    fourT : Rule₀ (c ▷ t ⊗ w) (t ⊗ x)
    five : Rule₀ (M ▷ R) (R ▷ M)
    six : Rule₀ (p ▷ t) id
    sevenP : Rule₀ (o ⊗ w ▷ c) (o ⊗ w)
    sevenT : Rule₀ (c ▷ u ⊗ w) (u ⊗ w)
    eight : Rule₀ (L ▷ R ▷ L) (R ▷ M)
    nine : Rule₀ (z ⊗ w) (z ⊗ (t ▷ p))

    -- Same laws with a retained control. Interchange may share such
    -- controls: that is CNT.3, and no active targets are shared.
    twoR : ∀ i → Rule₀ (flip i ▷ flip i) id
    fiveR : ∀ i j → Rule₀ (flip i ▷ flip j) (flip j ▷ flip i)
    fiveC : ∀ i → Rule₀ (w ⊗ flip i ▷ c) (c ▷ w ⊗ flip i)
    eightR : ∀ i → Rule₀ (flip i ⊗ w ▷ c ▷ flip i ⊗ w) (c ▷ w ⊗ flip i)

    -- Instances of the same wiring equations on four wires.
    a-f : Rule₀ (a ▷ f) (f ▷ a)                   -- CNT.3
    a-g : Rule₀ (a ▷ g ▷ a) (g ▷ q)             -- CNT.8
    b-f : Rule₀ (f ▷ b ▷ f) (b ▷ q)             -- CNT.8
    b-g : Rule₀ (b ▷ g) (g ▷ b)                   -- CNT.5
    q-g : Rule₀ (q ▷ g) (g ▷ q)                   -- CNT.5
    f-q : Rule₀ (f ▷ q) (q ▷ f)                   -- CNT.3

    -- Strict symmetric monoidal wiring. These parametrise *only*
    -- rebracketing and rerouting, independently of generator meanings.
    left : ∀ {v : Circuit i j} → Rule₀ (id {0} ⊗ v) v
    right₂ : ∀ {v : Circuit 2 2} → Rule₀ (v ⊗ id {0}) v
    right : ∀ {v : Circuit 1 1} → Rule₀ (v ⊗ id {0}) v
    s₀ : ∀ {v : Circuit 0 0} → Rule₀ (v ⊗ id {0}) v
    assoc₂ : ∀ {v : Circuit 1 1} {y : Circuit i j} {r : Circuit k l} → Rule₀ ((v ⊗ y) ⊗ r) (v ⊗ y ⊗ r)
    shift : ∀ {v : Circuit 0 0} {F : Circuit i j} {G : Circuit k l} → Rule₀ (F ⊗ (v ⊗ G)) (v ⊗ (F ⊗ G))
    sc : ∀ {v w : Circuit 0 0} → Rule₀ (v ⊗ w) (w ⊗ v)
    assoc₀ : ∀ {v : Circuit 0 0} {y : Circuit i j} {r : Circuit k l} →
      Rule₀ ((v ⊗ y) ⊗ r) (v ⊗ y ⊗ r)
    assoc₁ : ∀ {v : Circuit 0 1} {y : Circuit i j} {r : Circuit k l} →
      Rule₀ ((v ⊗ y) ⊗ r) (v ⊗ y ⊗ r)
    shuffle : ∀ {a b d e} → Rule₀ (h a b d e ▷ h a d b e) id
    route-around : ∀ {i j k l i′ j′ k′ l′}
      (F : Circuit i i′) (G : Circuit j j′) (J : Circuit k k′) (K : Circuit l l′) →
      Rule₀ ((F ⊗ G) ⊗ (J ⊗ K) ▷ h i′ j′ k′ l′)
            (h i j k l ▷ (F ⊗ J) ⊗ (G ⊗ K))
    duplicate : ∀ b i j → Rule₀ (dup b (i + j)) (dup b i ⊗ dup b j ▷ h i i j j)
    natural : ∀ {F : Circuit i j} {G : Circuit k l} →
      Rule₀ (F ⊗ G ▷ β j l) (β i k ▷ G ⊗ F)
    swap0 : Rule₀ (β 0 0) id
    swap1 : Rule₀ (β 1 1) s
    dup-swap : ∀ B i → Rule₀ (dup B i ▷ β i i) (dup (B ▷ s) i)
    dup-cong-s : ∀ B → Rule₀ (s ▷ dup B 2) (dup B 2 ▷ s ⊗ s)
    du1 : ∀ B → Rule₀ (dup B 1) B
    du2 : ∀ B → Rule₀ (dup B 2) (B ⊗ B ▷ h 1 1 1 1)
    arrange : ∀ {v : Circuit 0 1} {U Y : Circuit 2 2} →
      Rule₀ (((w ⊗ v ▷ U) ⊗ (w ⊗ v ▷ Y)) ▷ h 1 1 1 1)
            ((id {2} ⊗ (v ⊗ v)) ▷ (h 1 1 1 1 ▷ U ⊗ id {2} ▷ h 1 1 1 1) ▷ (h 1 1 1 1 ▷ id {2} ⊗ Y ▷ h 1 1 1 1))
    send : ∀ {v : Circuit 0 1} → Rule₀ (v ⊗ w ▷ s) (w ⊗ v)
    bare : ∀ {v : Circuit 0 1} → Rule₀ (v ⊗ id {0}) v
    bareT : ∀ {v : Circuit 1 0} → Rule₀ (v ⊗ id {0}) v
  open Theory Rule₀ public

  private variable
    o′ : ℕ
    F F′ : Circuit i j
    G′ : Circuit j k

  infixr 2 _◆_
  _◆_ : ∀ {v y r : Circuit i j} → v ≈ y → y ≈ r → v ≈ r
  _◆_ = trans

  infixr 3 _≫_ _≪_
  _≫_ : ∀ {v y : Circuit i j} → v ≈ y → (r : Circuit j k) → v ▷ r ≈ y ▷ r
  e₁ ≫ r = seq e₁ refl
  _≪_ : (r : Circuit i j) → ∀ {v y : Circuit j k} → v ≈ y → r ▷ v ≈ r ▷ y
  r ≪ e₁ = seq refl e₁

  push : ∀ {v : Circuit i j} {y : Circuit j k} {r : Circuit i k} {t : Circuit k l} →
          v ▷ y ≈ r → v ▷ y ▷ t ≈ r ▷ t
  push p = sym assoc ◆ seq p refl

  del : ∀ {v : Circuit i j} {y : Circuit j i} {t : Circuit i l} →
          v ▷ y ≈ id → v ▷ y ▷ t ≈ t
  del p = push p ◆ left-unit

  slide : ∀ {v : Circuit i j} {y : Circuit j k} {r : Circuit i l} {h : Circuit l k} {t : Circuit k o′} →
          v ▷ y ≈ r ▷ h → v ▷ y ▷ t ≈ r ▷ h ▷ t
  slide p = push p ◆ assoc

  zip : ∀ {v : Circuit i j} {y : Circuit k l} → v ⊗ id ▷ id ⊗ y ≈ v ⊗ y
  zip = sym interchange ◆ par right-unit left-unit
  zag : ∀ {v : Circuit i j} {y : Circuit k l} → id ⊗ y ▷ v ⊗ id ≈ v ⊗ y
  zag = sym interchange ◆ par left-unit right-unit

  -- Moving a scalar through an arbitrary composition.
  sc-before : ∀ {v : Circuit 0 0} {y : Circuit i j} → (v ⊗ id) ▷ y ≈ v ⊗ y
  sc-before = seq refl (sym (axiom left)) ◆ zip

  sc-after : ∀ {v : Circuit 0 0} {y : Circuit i j} → y ▷ (v ⊗ id) ≈ v ⊗ y
  sc-after = seq (sym (axiom left)) refl ◆ zag

  sc-seq : ∀ {v r : Circuit 0 0} {y : Circuit i j} {t : Circuit j k} →
       (v ⊗ y) ▷ (r ⊗ t) ≈ (v ⊗ r) ⊗ (y ▷ t)
  sc-seq = sym interchange ◆ par (sym (seq (axiom s₀) (axiom left)) ◆ zip) refl

  sc-l : ∀ {v : Circuit 0 0} {y : Circuit i j} {t : Circuit j k} →
       (v ⊗ y) ▷ t ≈ v ⊗ (y ▷ t)
  sc-l = seq refl (sym (axiom left)) ◆ sym interchange ◆ par right-unit refl

  sc-r : ∀ {v : Circuit 0 0} {y : Circuit i j} {t : Circuit j k} →
       y ▷ (v ⊗ t) ≈ v ⊗ (y ▷ t)
  sc-r = seq (sym (axiom left)) refl ◆ sym interchange ◆ par left-unit refl

  -- X^2 follows by preparing a one as the control of CNT.2.
  xp : p ⊗ w ▷ c ▷ c ≈ p ⊗ (x ▷ x)
  xp = push (axiom fourP) ◆ seq (sym zag) refl ◆ assoc ◆ seq refl (axiom fourP)
       ◆ sym interchange ◆ par left-unit refl
  cancel-p : ∀ {r y : Circuit 1 1} → p ⊗ r ≈ p ⊗ y → r ≈ y
  cancel-p {r} {y} h₁ = sym (un r) ◆ seq h₁ refl ◆ un y
    where
      un : (a : Circuit 1 1) → (p ⊗ a ▷ t ⊗ w) ≈ a
      un a = sym interchange ◆ par (axiom six) right-unit ◆ axiom left
  xx : x ▷ x ≈ id
  xx = cancel-p (sym xp ◆ seq refl (axiom two) ◆ right-unit)
  ou : o ▷ u ≈ id
  ou = assoc ◆ seq refl (del xx) ◆ axiom six

  fiveX : ∀ i → flip i ▷ x ≈ x ▷ flip i
  fiveX i = push (seq (sym (axiom left)) refl ◆ zag ◆ sym zip)
    ◆ assoc ◆ seq refl (slide (axiom (fiveC i)))
    ◆ seq refl (seq refl (zag ◆ sym zip ◆ seq refl (axiom left)))
    ◆ seq refl (sym assoc) ◆ sym assoc

  -- Specialise CNT.5 and CNT.8 at a freshly prepared control, then
  -- cancel that control with CNT.6. X is never a primitive gate.
  private
    V₂ : Circuit 2 3
    V₂ = p ⊗ id {2}

    cut : ∀ {H Y : Circuit 2 2} → p ⊗ H ≈ p ⊗ Y → H ≈ Y
    cut {H} {Y} e₁ = sym (un H) ◆ seq e₁ refl ◆ un Y
      where
        un : ∀ (T : Circuit 2 2) → p ⊗ T ▷ t ⊗ id {2} ≈ T
        un T = sym interchange ◆ par (axiom six) right-unit ◆ axiom left

    first : V₂ ▷ L ≈ p ⊗ (x ⊗ w)
    first = seq (par refl (sym tensor-id) ◆ sym (axiom assoc₁)) refl
      ◆ sym interchange ◆ par (axiom fourP) left-unit ◆ axiom assoc₁

    first′ : (v : Circuit 2 2) → p ⊗ v ▷ L ≈ p ⊗ (v ▷ x ⊗ w)
    first′ v = seq (sym zag) refl ◆ assoc ◆ seq refl first ◆ sym interchange ◆ par left-unit refl

    second : V₂ ▷ M ≈ p ⊗ (w ⊗ x)
    second = push zip ◆ push (first′ s) ◆ sym interchange ◆ par right-unit
      (seq (seq (sym (axiom swap1)) refl ◆ sym (axiom natural) ◆ seq refl (axiom swap1)) refl ◆ assoc ◆ seq refl (axiom shuffle) ◆ right-unit)

  fiveXX : w ⊗ x ▷ c ≈ c ▷ w ⊗ x
  fiveXX = cut (sym (sym interchange ◆ par right-unit refl)
            ◆ seq (sym second) refl ◆ assoc ◆ seq refl (axiom five)
            ◆ push zip ◆ seq (sym zag) refl ◆ assoc ◆ seq refl second
            ◆ sym interchange ◆ par left-unit refl)

  eightX : x ⊗ w ▷ c ▷ x ⊗ w ≈ c ▷ w ⊗ x
  eightX = cut (par refl (sym assoc) ◆ sym (first′ _)
            ◆ seq (sym (sym interchange ◆ par right-unit refl)) refl
            ◆ seq (seq (sym first) refl) refl ◆ assoc ◆ assoc
            ◆ seq refl (axiom eight) ◆ push zip ◆ seq (sym zag) refl ◆ assoc ◆ seq refl second
            ◆ sym interchange ◆ par left-unit refl)

  f-f : f ▷ f ≈ id
  f-f = assoc ◆ seq refl assoc ◆ seq refl (seq refl (del (axiom shuffle)))
      ◆ seq refl (push (sym interchange ◆ par (axiom two) left-unit ◆ tensor-id) ◆ left-unit)
      ◆ axiom shuffle
