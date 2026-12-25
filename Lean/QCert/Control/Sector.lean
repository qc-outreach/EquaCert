import QCert.CompleteOn
import QCert.Quantum.Rotation

/-! Fixed-control sectors of complex one-qubit actions, independent of syntax. -/
noncomputable section
namespace QCert.Control
open Quantum
open scoped Real Classical
open Function (update)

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

/-- For a fixed input, the inner action may be replaced on just the
two assignments obtained by varying the active wire. -/
theorem act_congr (t : I) (m : Mat₂) {f g : State I} {s : Bits I}
    (h : ∀ i, f (Function.update s t i) = g (Function.update s t i)) :
    act t m f s = act t m g s := by
  rw [act, act, h, h]

variable {t b : I} {l : List I}

def live (l : List I) (s : Bits I) := ∀ i ∈ l, s i = 1

def block (l : List I) (s : Bits I) (m : Mat₂) : Mat₂ :=
  if live l s then m else 1

theorem block_update (ht : t ∉ l) (s : Bits I) (j : Fin 2) (m : Mat₂) :
    block l (update s t j) m = block l s m := by
  have h (i : I) (hi : i ∈ l) : update s t j i = s i :=
    Function.update_of_ne (by rintro rfl; exact ht hi) _ _
  have e : live l (update s t j) ↔ live l s :=
    ⟨fun p i hi => (h i hi).symm.trans (p i hi), fun p i hi => (h i hi).trans (p i hi)⟩
  simp only [block, e]

def Sector (t : I) (s : Bits I) (u : Op I) (m : Mat₂) : Prop :=
  ∀ (f : State I) (i : Fin 2), u f (update s t i) = act t m f (update s t i)

namespace Sector
variable {s : Bits I} {u v : Op I} {m n : Mat₂}

theorem apply (p : Sector t s u m) (f : State I) : u f s = act t m f s := by
  simpa only [Function.update_eq_self] using p f (s t)

theorem mul (p : Sector t s u m) (q : Sector t s v n) : Sector t s (u * v) (m * n) := by
  intro f i
  change u (v f) _ = _
  rw [p, ← act_mul]
  simp only [act, Function.update_idem, q f]

theorem one (t : I) (s : Bits I) : Sector t s 1 1 := by
  intro f i
  rw [act_one]
  rfl

theorem self (t : I) (s : Bits I) (m : Mat₂) : Sector t s (action t m) m :=
  fun _ _ => rfl
end Sector

theorem apart (ne : b ≠ t) (m n : Mat₂) (f : State I) (s : Bits I) :
    act b m (act t n f) s = act t n (act b m f) s := by
  simp only [act, Function.update_of_ne ne, Function.update_of_ne ne.symm,
    Function.update_comm ne]
  ring

def activeRow (t : I) (i : Fin 2) : Bits I := update (fun _ => 1) t i

def toMatrix (u : Op I) : Matrix (Bits I) (Bits I) ℂ :=
  fun i j => u (fun k => if k = j then 1 else 0) i

/-- A controlled action on a target with arbitrary spectators. -/
def Controlled (l : List I) (t : I) (u : Op I) (m : Mat₂) : Prop :=
  ∀ s, Sector t s u (block l s m)

theorem Controlled.one (l : List I) (t : I) : Controlled l t 1 1 := by
  intro s
  simpa only [block, ite_self] using Sector.one t s

theorem Controlled.mul {u v : Op I} {m n : Mat₂}
    (hu : Controlled l t u m) (hv : Controlled l t v n) :
    Controlled l t (u * v) (m * n) := by
  intro s
  by_cases h : live l s <;>
    simpa only [block, h, if_true, if_false, mul_one] using (hu s).mul (hv s)

theorem Controlled.activeEntry {u : Op I} {m : Mat₂} (p : Controlled l t u m) (i j : Fin 2) :
    toMatrix u (activeRow t i) (activeRow t j) = m i j := by
  have on : live l (fun _ => 1) := fun _ _ => rfl
  have inj (a b : Fin 2) : activeRow t a = activeRow t b ↔ a = b :=
    ⟨fun e => by simpa [activeRow] using congrFun e t, fun e => e ▸ rfl⟩
  rw [toMatrix]
  change u _ (update (fun _ => 1) t i) = _
  rw [p (fun _ => 1), block, if_pos on]
  unfold activeRow at inj ⊢
  simp only [act, Function.update_self, Function.update_idem, inj]
  fin_cases j <;> simp

/-- Lift a completeness theorem on target matrices through any compiler
whose primitive evaluations satisfy the sector invariant. -/
theorem complete_of_sectors {X A : Type*} {Γ : WRel X} {encode : A → Word X}
    {sem : A → Mat₂} (complete : CompleteOn Γ encode sem) (run : Word X → Op I)
    (correct : ∀ a, Controlled l t (run (encode a)) (sem a)) :
    CompleteOn Γ encode (fun a => toMatrix (run (encode a))) := by
  apply complete.of_reflection
  intro u v e
  apply Matrix.ext
  intro i j
  rw [← (correct u).activeEntry i j, ← (correct v).activeEntry i j, e]

end QCert.Control
