/-
Copyright (c) 2026 QCert contributors. All rights reserved.
-/
import QCert.Minimality.OnWidth

/-!
# From words of placed gates to a PROP presentation

Each letter already specifies its wires. An emitter realizes it as a circuit
of the same width. Words list letters in execution order, so translation
reverses multiplication in the operator order of circuits.
-/

namespace QCert.Placed

open Minimality

variable {X Gate : ℕ → Type}
variable (σ : Gate 2) (Γ : ∀ n, WRel (X n)) (emit : ∀ {n}, X n → Circuit Gate n)

/-- Execute the emitted circuits from left to right. -/
def translate {n : ℕ} (u : Word (X n)) : Circuit Gate n :=
  Minimality.seq (u.toList.map emit)

@[simp] theorem translate_mul {n : ℕ} (u v : Word (X n)) :
    translate emit (u * v) = translate emit v * translate emit u := by
  simp only [translate, FreeMonoid.toList_mul, List.map_append, seq_append]

@[simp] theorem translate_of {n : ℕ} (x : X n) :
    translate emit (FreeMonoid.of x) = emit x := by
  simp [translate]

@[simp] theorem translate_one {n : ℕ} :
    translate emit (1 : Word (X n)) = 1 := rfl

/-- An instance of a source axiom, carrying its original wire count. -/
structure Axiom where
  width : ℕ
  lhs : Word (X width)
  rhs : Word (X width)
  rule : Γ width lhs rhs

/-- Present the emitted equations at their source widths. -/
def presentation : PropPresentation Gate where
  swap := σ
  Ax := Axiom Γ
  arity := Axiom.width
  lhs a := translate emit a.lhs
  rhs a := translate emit a.rhs

/-- Every source derivation gives a PROP proof at exactly the same width. -/
theorem proves {n : ℕ} {u v : Word (X n)} (h : QCert.Derivable (Γ n) u v) :
    (presentation σ Γ emit).Proves n (translate emit u) (translate emit v) := by
  change ConGen.Rel (Γ n) u v at h
  induction h with
  | of u v r =>
    have ax := PropPresentation.Base.ax (P := presentation σ Γ emit) (S := fun _ => True)
      ⟨n, u, v, r⟩ trivial
    exact OnWidth.rule_derivable ax
  | refl _ => exact Derivable.refl _
  | symm _ ih => exact Derivable.symm ih
  | trans _ _ ih₁ ih₂ => exact Derivable.trans ih₁ ih₂
  | mul _ _ ih₁ ih₂ =>
    rw [translate_mul, translate_mul]
    exact Derivable.mul ih₂ ih₁

end QCert.Placed
