import QCert.CompleteOn
import QCert.Delorme.Derive
import QCert.Delorme.Induction

/-!
# Delorme, Theorem 3.33

Compare controlled one-target words as exact complex matrices. The all-active
block still contains the entire target matrix, including the scalar phase.
The conclusion is an inductively generated derivation on the named wires.
-/

noncomputable section
namespace Delorme

/-- Raw real labels are retained, in particular before halving an Rx angle. -/
inductive TargetWord where
  | scalar (a : ℝ)
  | z (a : ℝ)
  | x (a : ℝ)
  | rx (a : ℝ)
  | unit
  | seq (u v : TargetWord)

namespace TargetWord

def matrix : TargetWord → Mat₂
  | .scalar a => pGate a
  | .z a => zGate a
  | .x a => xGate a
  | .rx a => pGate (-(a / 2)) * xGate a
  | .unit => 1
  | .seq u v => u.matrix * v.matrix

abbrev Basis (n : ℕ) := (Fin n → Bool) × Fin 2

/-- The diagonal control blocks are identity except at the all-ones string.
    For zero controls the unique block is active. -/
def controlled (w : TargetWord) (n : ℕ) : Matrix (Basis n) (Basis n) ℂ :=
  fun i j =>
    if i.1 = j.1 then
      if ∀ k, i.1 k = true then w.matrix i.2 j.2 else (1 : Mat₂) i.2 j.2
    else 0

theorem active (w : TargetWord) (n : ℕ) (i j : Fin 2) :
    w.controlled n (fun _ => true, i) (fun _ => true, j) = w.matrix i j := by
  simp [controlled]

theorem controlled_iff {u v : TargetWord} {n : ℕ} :
    u.controlled n = v.controlled n ↔ u.matrix = v.matrix := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    rw [← active u n, ← active v n, h]
  · intro h
    apply Matrix.ext
    intro i j
    simp only [controlled, h]

end TargetWord

variable {I G : Type} [Monoid G]

namespace TargetWord

def emit (q : Gates I G) (l : List I) (t : I) : TargetWord → G
  | .scalar a => (q.ctrl l t).p a
  | .z a => (q.ctrl l t).z a
  | .x a => (q.ctrl l t).x a
  | .rx a => q.rx l t a
  | .unit => 1
  | .seq u v => u.emit q l t * v.emit q l t

/-- Expand into a list of primitive letters, with no control operator. -/
def compile (w : TargetWord) (l : List I) (t : I) : Circuit I :=
  w.emit (rawGates I) l t

theorem map_emit {H : Type} [Monoid H] (w : TargetWord) (q : Gates I G) (f : G →* H)
    (l : List I) (t : I) :
    w.emit (q.map f) l t = f (w.emit q l t) := by
  induction w with
  | scalar a | z a | x a => rw [emit, Gates.map_ctrl, emit]; rfl
  | rx a => exact q.map_rx f l t a
  | unit => exact (map_one f).symm
  | seq u v iu iv => rw [emit, iu, iv, emit, map_mul]

theorem word (w : TargetWord) {q : Gates I G} {l : List I} {t : I}
    (f : Faithful (q.ctrl l t)) : Word (q.ctrl l t) (w.emit q l t) w.matrix := by
  induction w with
  | scalar a => exact .p a
  | z a => exact .z a
  | x a => exact .x a
  | rx a =>
    rw [emit, Gates.rx_eq_rot f]
    exact .mul (.p (-(a / 2))) (.x a)
  | unit => exact .unit
  | seq _ _ iu iv => exact .mul iu iv

theorem projected (w : TargetWord) {l : List I} {t : I}
    (f : Faithful ((quotientGates I).ctrl l t)) :
    Word ((quotientGates I).ctrl l t) (project I (w.compile l t)) w.matrix := by
  rw [compile, ← map_emit]
  exact w.word f

end TargetWord

/-- Completeness of the target language at a fixed placement, with the
uncontrolled target matrix as the observable. -/
theorem completeOnTarget (l : List I) (t : I) (hl : l.Nodup) (ht : t ∉ l) :
    QCert.CompleteOn Equation (fun w : TargetWord => w.compile l t) TargetWord.matrix := by
  have f : Faithful ((quotientGates I).ctrl l t) := (quotientRules I).complete l t hl ht
  apply QCert.CompleteOn.of_quotient
  exact fun u v h => f.same (u.projected f) (v.projected f) h

/-- For distinct controls and a fresh target, exact equality of the controlled
    matrices gives a derivation between the two primitive circuits. -/
theorem theorem3_33 (l : List I) (t : I) (hl : l.Nodup) (ht : t ∉ l)
    (u v : TargetWord) (h : u.controlled l.length = v.controlled l.length) :
    Derivable (u.compile l t) (v.compile l t) := by
  exact (completeOnTarget l t hl ht).of_reflection
    (fun w => w.controlled l.length) (fun _ _ => TargetWord.controlled_iff.mp) u v h

def controlWires (n : ℕ) := ((List.finRange n).map Fin.castSucc).reverse

theorem controlWires_nodup (n : ℕ) : (controlWires n).Nodup :=
  List.nodup_reverse.mpr ((List.nodup_finRange n).map (Fin.castSucc_injective n))

theorem last_not_control (n : ℕ) : Fin.last n ∉ controlWires n := by
  simp [controlWires, Fin.castSucc_ne_last]

/-- The ordered instance uses exactly n controls and one target, so even
    intermediate steps of a derivation cannot introduce ancillary wires. -/
theorem theorem3_33_fin (n : ℕ) (u v : TargetWord) (h : u.controlled n = v.controlled n) :
    Derivable (u.compile (controlWires n) (Fin.last n)) (v.compile (controlWires n) (Fin.last n)) := by
  apply theorem3_33 _ _ (controlWires_nodup n) (last_not_control n)
  rw [show (controlWires n).length = n by simp [controlWires]]
  exact h

end Delorme
