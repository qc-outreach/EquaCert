{-# OPTIONS --safe #-}
module Typed.CNOT.Faithful where

open import Typed.CNOT.Zero
import Typed.CNOT.Evaluate as E
open import Typed.CNOT.Source using (_≃_)
open import Data.Vec.Base using ([] ; _∷_)
import Relation.Binary.PropositionalEquality as P₀

-- Two ways to draw the very same diagram. In the first drawing all
-- ports are visible. In the second the last n wires are called by
-- name, in wire order, and occur only as controls. Read-only wires
-- are *not* variables subject to a semantic principle of case analysis.
module Port (n : ℕ) where
  module N = E n

  readers : ∀ {i} → (Fin i → Fin n) → N.Circuit 0 i
  readers {zero} ϕ = N.id
  readers {suc i} ϕ = (N.o N.▷ N.flip (ϕ zero)) N.⊗ readers (λ j → ϕ (suc j))

  -- In this view a copy is one zero and one CX per retained input.
  -- No CNOT is removed. With ordinary gates the n wires are just idle.
  data View : ∀ {i j} → Circuit (i + n) (j + n) → N.Circuit i j → Set where
    pass : ∀ {i j} (U : C.Circuit i j) → View (F U ⊗ id {n}) (N.Lft U)
    read-all : View {0} {n} (Δ n ▷ β n n) (readers (λ i → i))
    serial : ∀ {i j k} {A : Circuit (i + n) (j + n)} {B : Circuit (j + n) (k + n)}
             {Y : N.Circuit i j} {Z : N.Circuit j k} →
             View A Y → View B Z → View (A ▷ B) (Y N.▷ Z)
    loop : ∀ {i j} {A : Circuit (i + n) (j + n)} {Y : N.Circuit i j} →
             View A Y → View (z ⊗ A) (N.z N.⊗ Y)

  one-bit : ∀ {i} (ϕ : Fin i → Fin n) j →
        N.act (N.wire ϕ) (var j) N.≈ N.flip (ϕ j)
  one-bit {suc i} ϕ zero = N.trans (N.seq N.refl (N.k0 (λ j → ϕ (suc j)))) N.right-unit
  one-bit {suc i} ϕ (suc j) = one-bit (λ k → ϕ (suc k)) j

  reads : ∀ {i} (ϕ : Fin i → Fin n) →
       N.writes (N.inputs ϕ) N.≈ readers ϕ
  reads {zero} ϕ = N.refl
  reads {suc i} ϕ = N.par (N.seq N.refl (one-bit (λ j → j) (ϕ zero))) (reads (λ j → ϕ (suc j)))

-- Proofs may use either notation at intermediate steps. Every named
-- control remains an actual wire at both endpoints of "retained".
data Step : Rule where
  plain : ∀ {U V : Circuit i j} → Rule₀ U V → Step U V
  retained : ∀ {n l k} {U V : Circuit (k + n) (l + n)} {Y Z : W.Circuit n k l} →
    Port.View n U Y → Port.View n V Z → W._≈_ n Y Z → Step U V
module D = Theory Step
open D public using () renaming (_≈_ to _≋_)

embed : ∀ {U V : Circuit i j} → U ≈ V → U ≋ V
embed (axiom x₁) = D.axiom (plain x₁)
embed refl = D.refl
embed (sym p₁) = D.sym (embed p₁)
embed (trans p₁ p₂) = D.trans (embed p₁) (embed p₂)
embed (seq p₁ p₂) = D.seq (embed p₁) (embed p₂)
embed (par p₁ p₂) = D.par (embed p₁) (embed p₂)
embed assoc = D.assoc
embed left-unit = D.left-unit
embed right-unit = D.right-unit
embed tensor-id = D.tensor-id
embed interchange = D.interchange

infixr 2 _⋆_
_⋆_ : ∀ {U V Y : Circuit i j} → U ≋ V → V ≋ Y → U ≋ Y
_⋆_ = D.trans

graph : (U : C.Circuit i j) → Circuit i (j + i)
graph {i} U = (Δ i ▷ β i i) ▷ F U ⊗ id {i}

meet : (U V : C.Circuit i j) → Circuit i j
meet {i} {j} U V = Δ i ▷ F U ⊗ F V ▷ ∇ j

in-graph : (U V : C.Circuit i j) →
  meet U V ≈ graph U ▷ (id {j} ⊗ F V ▷ ∇ j)
in-graph {i} U V = seq refl (seq (sym zip) refl ◆ assoc) ◆ sym assoc
  ◆ seq (seq (sym (symmetric i)) refl) refl

outside : (U V : C.Circuit i j) →
  meet U V ≈ graph V ▷ (β j i ▷ (F U ⊗ id {j} ▷ ∇ j))
outside {i} U V = seq refl (seq (sym zag) refl ◆ assoc) ◆ sym assoc
  ◆ seq (seq (sym (symmetric i)) refl ◆ assoc ◆ seq refl (sym (axiom natural)) ◆ sym assoc
        ◆ seq (seq (sym (symmetric i)) refl) refl) refl ◆ assoc

identical : (U : C.Circuit i j) → meet U U ≈ F U
identical {j = j} U = sym assoc ◆ seq (sym (copy U)) refl ◆ assoc ◆ seq refl (cancel-Δ j) ◆ right-unit

same : ∀ (U V : C.Circuit i j) → graph U ≋ graph V → F U ≋ F V
same U V h₁ = embed (sym (identical U) ◆ in-graph U U) ⋆ D.seq h₁ D.refl
    ⋆ embed (sym (in-graph V U) ◆ outside V U) ⋆ D.seq h₁ D.refl
    ⋆ embed (sym (outside V V) ◆ identical V)

empty : ∀ (U : C.Circuit i j) → graph U ≋ z ⊗ graph U → F U ≋ T i ▷ z ⊗ V j
empty U h₁ = embed (sym (identical U) ◆ in-graph U U) ⋆ D.seq h₁ D.refl
    ⋆ embed (sc-l ◆ par refl (sym (in-graph U U) ◆ identical U) ◆ dead U)

-- Faithfulness on all finite bit registers, including the empty one.
faithful : ∀ {i j} (U V : C.Circuit i j) → U ≃ V → F U ≋ F V
faithful {i} {j} U V eq = conclude
  where
    open Port i
    use : ∀ (G′ : C.Circuit i j) → N.lifted G′ N.≈ (readers (λ x → x) N.▷ N.Lft G′)
    use G′ = N.seq (reads (λ x → x)) N.refl
    wire′ : ∀ (G′ : C.Circuit i j) → View (graph G′) (readers (λ x → x) N.▷ N.Lft G′)
    wire′ G′ = serial read-all (pass G′)
    failed : ∀ (G′ : C.Circuit i j) → N.lifted G′ N.≈ N.z N.⊗ N.lifted G′ → graph G′ ≋ z ⊗ graph G′
    failed G′ h₁ = D.axiom (retained (wire′ G′) (loop (wire′ G′))
                       (N.trans (N.sym (use G′)) (N.trans h₁ (N.par N.refl (use G′)))))
    conclude : F U ≋ F V
    conclude with N.Compare.split U V eq
    ... | inj₁ h₁ = same U V (D.axiom (retained (wire′ U) (wire′ V)
                         (N.trans (N.sym (use U)) (N.trans h₁ (use V)))))
    ... | inj₂ (h₁ , h₂) = empty U (failed U h₁) ⋆ D.sym (empty V (failed V h₂))
