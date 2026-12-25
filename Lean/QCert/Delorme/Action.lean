import QCert.Delorme.Derive
import QCert.Delorme.Single

/-!
# State semantics of the primitive circuit language

Matrices use input-first indices. A circuit acts on complex functions of
the output bits by summing against each input row. Matrix multiplication
in circuit order therefore agrees with composition of these actions.
-/

noncomputable section
namespace Delorme
open scoped Real

abbrev Bits (I : Type) := I → Fin 2
abbrev State (I : Type) := Bits I → ℂ
abbrev Op (I : Type) := Function.End (State I)

variable {I : Type} [DecidableEq I]

def act (t : I) (m : Mat₂) (f : State I) (s : Bits I) : ℂ :=
  m (s t) 0 * f (Function.update s t 0) + m (s t) 1 * f (Function.update s t 1)

def action (t : I) (m : Mat₂) : Op I := act t m

theorem act_mul (t : I) (m n : Mat₂) (f : State I) (s : Bits I) :
    act t m (act t n f) s = act t (m * n) f s := by
  simp only [act, Function.update_self, Function.update_idem, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem act_one (t : I) (f : State I) (s : Bits I) : act t 1 f s = f s := by
  have e := Function.update_eq_self t s
  unfold act
  generalize s t = i at e ⊢
  fin_cases i <;> simp [Matrix.one_apply] <;> exact congrArg f e

theorem act_p (t : I) (x : ℝ) (f : State I) (s : Bits I) :
    act t (pGate x) f s = cis x * f s := by
  rw [← act_one t f s]
  simp only [act, pGate, Matrix.smul_apply, smul_eq_mul, mul_add, mul_assoc]

theorem act_z (t : I) (x : ℝ) (f : State I) (s : Bits I) :
    act t (zGate x) f s = (if s t = 1 then cis x else 1) * f s := by
  have e := Function.update_eq_self t s
  unfold act
  generalize s t = i at e ⊢
  fin_cases i <;> simp [zGate] <;> exact congrArg f e

/-- A repeated index is the empty circuit, just as in `rawGates`. -/
def gatesOp (I : Type) [DecidableEq I] : Gates I (Op I) where
  p x f s := cis x * f s
  h t := action t hadamard
  z t x := action t (zGate x)
  c i j := if i ≠ j then fun f s =>
    if s i = 1 then f (Function.update s j (if s j = 0 then 1 else 0)) else f s
    else 1
  swap i j := if i ≠ j then fun f s =>
    f (Function.update (Function.update s i (s j)) j (s i))
    else 1

theorem act_c {a t : I} (ne : a ≠ t) (f : State I) (s : Bits I) :
    (gatesOp I).c a t f s = act t (if s a = 1 then xGate π else 1) f s := by
  simp only [gatesOp, if_pos ne]
  split
  · unfold act
    generalize s t = i
    fin_cases i <;> norm_num [xGate]
  · exact (act_one t f s).symm

/-- For a fixed input, the inner action may be replaced on just the
two assignments obtained by varying the active wire. -/
theorem act_congr (t : I) (m : Mat₂) {f g : State I} {s : Bits I}
    (h : ∀ i, f (Function.update s t i) = g (Function.update s t i)) :
    act t m f s = act t m g s := by
  rw [act, act, h, h]

theorem act_cz {a t : I} (ne : a ≠ t) (f : State I) (s : Bits I) :
    (gatesOp I).cz t a f s = act t (if s a = 1 then zGate π else 1) f s := by
  change act a hadamard ((gatesOp I).c t a (act a hadamard f)) s = _
  calc
    _ = act a hadamard (act a (if s t = 1 then xGate π else 1) (act a hadamard f)) s := by
      apply act_congr
      intro i
      rw [act_c ne.symm, Function.update_of_ne ne.symm]
    _ = act a (if s t = 1 then zGate π else 1) f s := by
      rw [act_mul, act_mul]
      split
      · rw [← zGate_basis]
      · rw [mul_one, hadamard_self]
    _ = _ := by
      by_cases ht : s t = 1 <;> by_cases ha : s a = 1 <;> simp [ha, ht, act_one, act_z]

private def runPrimitive : Primitive I → Op I
  | .p x => (gatesOp I).p x
  | .h i => (gatesOp I).h i
  | .z i x => (gatesOp I).z i x
  | .c i j _ => (gatesOp I).c i j
  | .swap i j _ => (gatesOp I).swap i j

/-- Evaluate the actual primitive list, without matching on control syntax. -/
def runCircuit : Circuit I →* Op I := FreeMonoid.lift runPrimitive

theorem map_run (I : Type) [DecidableEq I] : (rawGates I).map runCircuit = gatesOp I := by
  unfold Gates.map rawGates gatesOp
  rw [Gates.mk.injEq]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    funext i j
    by_cases h : i ≠ j
    · simp only [dif_pos h, runCircuit, FreeMonoid.lift_eval_of, runPrimitive, gatesOp, if_pos h]
    · simp only [dif_neg h, map_one, if_neg h]

end Delorme
