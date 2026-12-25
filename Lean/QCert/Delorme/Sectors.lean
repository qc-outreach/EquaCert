import QCert.Circuit.Level
import QCert.Delorme.Action
import QCert.Delorme.MatrixLaws
import QCert.Delorme.Completeness

/-!
# Semantics of the emitted primitive lists

Evaluate a circuit by applying its matrix to a column of test amplitudes.
This permits pointwise composition without expanding a sum over all wires.
In a fixed control sector the remaining operation is a two-by-two matrix.
-/

noncomputable section
namespace Delorme
open scoped Real Classical
open Function (update)
variable {I : Type} [DecidableEq I] {t b : I} {l : List I}

export QCert.Control (live block block_update Sector activeRow)
namespace Sector
export QCert.Control.Sector (apply mul one self)
end Sector

local notation "Q" => gatesOp I

private theorem quiet (hb : b ∉ l) (ne : b ≠ t)
    {u : Op I} {m : Mat₂} (p : ∀ s, Sector t s u (block l s m)) :
    wrap ((Q).h b) u = u := by
  have h : Commute ((Q).h b) u := by
    show (Q).h b * u = u * (Q).h b
    funext f s
    change act b hadamard (u f) s = u (act b hadamard f) s
    rw [(p s).apply, ← QCert.Control.apart ne]
    simp only [act, fun z => (p z).apply f, block_update hb]
  apply wfix _ h
  funext f s
  change act b hadamard (act b hadamard f) s = f s
  rw [act_mul, hadamard_self, act_one]

omit [DecidableEq I] in
private theorem live_cons (s : Bits I) : live (b :: l) s ↔ s b = 1 ∧ live l s := by
  simp [live]

private theorem toggle (ne : b ≠ t) (s : Bits I) :
    Sector t s ((Q).cz t b) (if s b = 1 then zGate π else 1) := by
  intro f i
  rw [act_cz ne, Function.update_of_ne ne]

private theorem echoSector (hl : l.Nodup) (ht : t ∉ l) (x : ℝ) (s : Bits I) :
    Sector t s ((Q).rx l t x) (block l s (rGate x)) := by
  induction l generalizing x s with
  | nil =>
    have p : Sector t s ((Q).p (-(x/2))) (pGate (-(x/2))) := by
      intro f i
      rw [act_p]
      rfl
    have h := Sector.self t s hadamard
    have v := p.mul ((h.mul (Sector.self t s (zGate x))).mul h)
    rw [← xGate_basis] at v
    simpa only [block, live, List.not_mem_nil, IsEmpty.forall_iff, implies_true, if_true] using v
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨ne, ht⟩ := not_or.mp (mt List.mem_cons.mpr ht)
    have k := ih hl ht (-(x/2))
    rw [Gates.rx_echo _ x (quiet hb (Ne.symm ne) k)]
    have c := toggle (Ne.symm ne) s
    have e := (((ih hl ht (x/2) s).mul c).mul (k s)).mul c
    have sq : zGate π * zGate π = 1 := by
      rw [zGate_add, ← two_mul]
      simpa only [zGate, cis_zero, cis_two_pi] using zGate_zero
    by_cases h : s b = 1 <;> by_cases y : live l s <;>
      simpa only [block, live_cons, h, y, and_true, and_false, true_and, false_and,
        if_true, if_false, mul_one, one_mul, sq, rMinus, rPlus] using e

private theorem gateSectors (hl : l.Nodup) (ht : t ∉ l) (x : ℝ) (s : Bits I) :
    Sector t s (((Q).ctrl l t).p x) (block l s (pGate x)) ∧
    Sector t s (((Q).ctrl l t).z x) (block l s (zGate x)) ∧
    Sector t s (((Q).ctrl l t).x x) (block l s (xGate x)) := by
  induction l generalizing x s t with
  | nil =>
    have h := Sector.self t s hadamard
    have p : Sector t s ((Q).p x) (pGate x) := by
      intro f i
      rw [act_p]
      rfl
    have z := Sector.self t s (zGate x)
    have v := (h.mul z).mul h
    rw [← xGate_basis] at v
    have e : live [] s := by simp [live]
    simp only [block, if_pos e]
    exact ⟨p, z, v⟩
  | cons b l ih =>
    have h := Sector.self t s hadamard
    have k := echoSector hl ht x s
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨ne, ht⟩ := not_or.mp (mt List.mem_cons.mpr ht)
    have p (a : ℝ) : Sector t s (((Q).ctrl l b).z a) (block (b :: l) s (pGate a)) := by
      intro f i
      have z := (ih (t := b) hl hb a (update s t i)).2.1
      rw [z.apply, block_update ht]
      by_cases y : live l s <;> by_cases u : s b = 1 <;>
        simp [block, live_cons, y, u, act_z, act_p, act_one, Function.update_of_ne (Ne.symm ne)]
    refine ⟨p x, ?_, ?_⟩
    · have v := (p (x/2)).mul ((h.mul k).mul h)
      by_cases y : live (b :: l) s <;>
        simpa only [block, y, if_true, if_false, mul_one, one_mul, hadamard_self, zFromR] using v
    · have v := (p (x/2)).mul k
      by_cases y : live (b :: l) s <;>
        simpa only [block, y, if_true, if_false, mul_one, xFromR] using v

/-- The compiler has exactly the specified action on every sector. -/
theorem eval_compile (hl : l.Nodup) (ht : t ∉ l) (w : TargetWord) (s : Bits I) :
    Sector t s (runCircuit (w.compile l t)) (block l s w.matrix) := by
  rw [TargetWord.compile, ← TargetWord.map_emit, map_run]
  revert s
  change QCert.Control.Controlled l t (w.emit (gatesOp I) l t) w.matrix
  induction w with
  | scalar x => exact fun s => (gateSectors hl ht x s).1
  | z x => exact fun s => (gateSectors hl ht x s).2.1
  | x x => exact fun s => (gateSectors hl ht x s).2.2
  | rx x => exact echoSector hl ht x
  | unit => exact QCert.Control.Controlled.one l t
  | seq u v a b => exact a.mul b

/-- The matrix of a primitive list. A basis column selects one output. -/
def denote (u : Circuit I) : Matrix (Bits I) (Bits I) ℂ :=
  QCert.Control.toMatrix (runCircuit u)

theorem activeEntry (hl : l.Nodup) (ht : t ∉ l) (w : TargetWord) (i j : Fin 2) :
    denote (w.compile l t) (activeRow t i) (activeRow t j) = w.matrix i j :=
  QCert.Control.Controlled.activeEntry (l := l) (eval_compile hl ht w) i j

/-- Delorme 3.33 on any set of named wires. -/
theorem theorem3_33_compiled (hl : l.Nodup) (ht : t ∉ l) (u v : TargetWord)
    (h : denote (u.compile l t) = denote (v.compile l t)) :
    Derivable (u.compile l t) (v.compile l t) := by
  exact QCert.Control.complete_of_sectors (l := l) (t := t) (completeOnTarget l t hl ht)
    runCircuit (eval_compile hl ht) u v h

/-- The order in Definition 3.9, with exactly n controls and one target. -/
def ordered (n : ℕ) (u : TargetWord) : Circuit (Fin (n+1)) :=
  u.compile (controlWires n) (Fin.last n)

export QCert.Control (activeIndex activeIndex_inj)

/-- Entrywise agreement, including the inactive identity and the two off-block regions. -/
theorem denote_ordered_level (n : ℕ) (u : TargetWord) :
    denote (ordered n u) = QCert.ofMat (d:= 2) (k:= n+1) (QCert.levelMat (activeIndex n) u.matrix) :=
  QCert.Control.Controlled.toLevel (n := n)
    (eval_compile (controlWires_nodup n) (last_not_control n) u)

theorem completeOrdered (n : ℕ) :
    QCert.CompleteOn Equation (ordered n) (fun w => denote (ordered n w)) :=
  QCert.Control.complete_of_level (n := n)
    (completeOnTarget _ _ (controlWires_nodup n) (last_not_control n))
    _ (denote_ordered_level n)

/-- Delorme, Theorem 3.33. Equality of the actual primitive-circuit matrices
gives a derivation on the same wires from the ten schemas and wire laws. -/
theorem theorem3_33_exact (n : ℕ) (u v : TargetWord)
    (h : denote (ordered n u) = denote (ordered n v)) :
    Derivable (ordered n u) (ordered n v) :=
  completeOrdered n u v h

end Delorme
