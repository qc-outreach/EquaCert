import QCert.Delorme.Placement
import QCert.Circuit.Eval

/-! Local operators for the placed Delorme gates. EquaCert indexes a matrix
by output then input, so each column gives the coefficients of one action. -/

noncomputable section
namespace Delorme.Placement

/-- The basis output of a deterministic gate with control or first wire at 0. -/
def pairOutput : Gate 2 → Bits (Fin 2) → Bits (Fin 2)
  | .cx, s => if s 0 = 1 then Function.update s 1 (if s 1 = 0 then 1 else 0) else s
  | .swap, s => Function.update (Function.update s 0 (s 1)) 1 (s 0)

def ops : QCert.GateOps Gate ℂ 2 where
  scalar
    | .p a => cis a
  gate1
    | .h => fun t s => hadamard (s 0) (t 0)
    | .z a => fun t s => zGate a (s 0) (t 0)
  gate2 g t s := if t = pairOutput g s then 1 else 0
  gate3 g := nomatch g

private theorem act_one_wire (m : Mat₂) (f : State (Fin 1)) (s : Bits (Fin 1)) :
    act 0 m f s = ∑ t : Bits (Fin 1), m (s 0) (t 0) * f t := by
  suffices (∑ t : Bits (Fin 1), m (s 0) (t 0) * f t) =
      ∑ b : Fin 2, m (s 0) b * f (Function.update s 0 b) by
    rw [this, Fin.sum_univ_two]
    rfl
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
  intro t
  change _ = m (s 0) (t 0) * f (Function.update s 0 (t 0))
  have h : Function.update s 0 (t 0) = t := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  rw [h]

theorem local_one (g : Gate 1) (f : State (Fin 1)) (s : Bits (Fin 1)) :
    (actions 1).single g 0 f s = ∑ t, ops.gate1 g t s * f t := by
  cases g with
  | h => exact act_one_wire hadamard f s
  | z a => exact act_one_wire (zGate a) f s

theorem local_two (g : Gate 2) (f : State (Fin 2)) (s : Bits (Fin 2)) :
    (actions 2).pair g 0 1 f s = ∑ t, ops.gate2 g t s * f t := by
  have h : (actions 2).pair g 0 1 f s = f (pairOutput g s) := by
    cases g with
    | cx => by_cases e : s 0 = 1 <;> simp [actions, gatesOp, pairOutput, e]
    | swap => simp [actions, gatesOp, pairOutput]
  rw [h]
  simp [ops, ite_mul]

end Delorme.Placement
