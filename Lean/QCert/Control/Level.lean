import QCert.Control.Sector
import QCert.Circuit.Level

/-! Fidelity of the all-active block for an ordered register. -/
noncomputable section
namespace QCert.Control
open Quantum
open scoped Classical

def controlWires (n : ℕ) := ((List.finRange n).map Fin.castSucc).reverse

theorem controlWires_nodup (n : ℕ) : (controlWires n).Nodup :=
  List.nodup_reverse.mpr ((List.nodup_finRange n).map (Fin.castSucc_injective n))

theorem last_not_control (n : ℕ) : Fin.last n ∉ controlWires n := by
  simp [controlWires, Fin.castSucc_ne_last]

/-- The basis indices of the two states on which the target acts. -/
def activeIndex (n : ℕ) (i : Fin 2) : Fin (2^(n+1)) :=
  finFunctionFinEquiv (activeRow (Fin.last n) i)

theorem activeIndex_inj (n : ℕ) : Function.Injective (activeIndex n) := by
  intro i j h
  have k : activeRow (Fin.last n) i = activeRow (Fin.last n) j := finFunctionFinEquiv.injective h
  simpa [activeRow] using congrFun k (Fin.last n)

private theorem activeRow_of_live (n : ℕ) (s : Bits (Fin (n+1))) (h : live (controlWires n) s) :
    activeRow (Fin.last n) (s (Fin.last n)) = s := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [activeRow]
  | cast j =>
    rw [activeRow, Function.update_of_ne (Fin.castSucc_ne_last j)]
    exact (h _ (by simp [controlWires])).symm

/-- An action whose controls occupy all remaining wires has precisely one
nontrivial two-dimensional block in EquaCert's basis ordering. -/
theorem Controlled.toLevel {n : ℕ} {u : Op (Fin (n+1))} {m : Mat₂}
    (p : Controlled (controlWires n) (Fin.last n) u m) :
    toMatrix u = QCert.ofMat (d := 2) (k := n+1) (QCert.levelMat (activeIndex n) m) := by
  let t := Fin.last n
  have ht : t ∉ controlWires n := last_not_control n
  apply Matrix.ext
  intro s r
  change toMatrix u s r = QCert.levelMat (activeIndex n) m (finFunctionFinEquiv s) (finFunctionFinEquiv r)
  by_cases on : live (controlWires n) s
  · obtain ⟨i, rfl⟩ : ∃ i, s = activeRow t i := ⟨_, (activeRow_of_live n s on).symm⟩
    by_cases out : ∃ j, r = activeRow t j
    · obtain ⟨j, rfl⟩ := out
      exact (p.activeEntry i j).trans (QCert.levelMat_apply_apply (activeIndex_inj n) m i j).symm
    · have off : ∀ j, activeIndex n j ≠ finFunctionFinEquiv r := fun j e => out ⟨j, (finFunctionFinEquiv.injective e).symm⟩
      have neq (j : Fin 2) : activeRow t j ≠ r := fun e => out ⟨j, e.symm⟩
      rw [QCert.levelMat_apply_of_right _ _ off, Matrix.one_apply, if_neg (show finFunctionFinEquiv (activeRow t i) ≠ finFunctionFinEquiv r from off i)]
      rw [toMatrix, (p _).apply, block, if_pos on]
      unfold activeRow at neq ⊢
      dsimp only [t] at neq ⊢
      simp only [act,Function.update_idem,if_neg (neq _),mul_zero,add_zero]
  · have off : ∀ j, activeIndex n j ≠ finFunctionFinEquiv s := by
      intro j e
      have eq : activeRow t j = s := finFunctionFinEquiv.injective e
      apply on
      intro k hk
      have kt : k ≠ t := by rintro rfl; exact ht hk
      rw [← eq, activeRow, Function.update_of_ne kt]
    rw [QCert.levelMat_apply_of_left _ off, Matrix.one_apply, toMatrix, (p _).apply,
      block, if_neg on, act_one]
    by_cases e : s = r <;> simp [e]

/-- A target completeness proof and a sector calculation suffice, independently
of the circuit alphabet and the equations chosen for the target. -/
theorem complete_of_level {n : ℕ} {X A : Type*} {Γ : WRel X} {encode : A → Word X}
    {sem : A → Mat₂} (complete : CompleteOn Γ encode sem)
    (eval : A → QCert.Op ℂ 2 (n+1))
    (level : ∀ a, eval a = QCert.ofMat (d := 2) (k := n+1) (QCert.levelMat (activeIndex n) (sem a))) :
    CompleteOn Γ encode eval := by
  apply complete.of_reflection
  intro u v h
  rw [level, level] at h
  exact QCert.ofMat_level_injective (activeIndex_inj n) h

end QCert.Control
