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

private theorem apart (ne : b ≠ t) (m n : Mat₂) (f : State I) (s : Bits I) :
    act b m (act t n f) s = act t n (act b m f) s := by
  simp only [act, Function.update_of_ne ne, Function.update_of_ne ne.symm,
    Function.update_comm ne]
  ring

local notation "Q" => gatesOp I

private theorem quiet (hb : b ∉ l) (ne : b ≠ t)
    {u : Op I} {m : Mat₂} (p : ∀ s, Sector t s u (block l s m)) :
    wrap ((Q).h b) u = u := by
  have h : Commute ((Q).h b) u := by
    show (Q).h b * u = u * (Q).h b
    funext f s
    change act b hadamard (u f) s = u (act b hadamard f) s
    rw [(p s).apply, ← apart ne]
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
  induction w with
  | scalar x => exact (gateSectors hl ht x s).1
  | z x => exact (gateSectors hl ht x s).2.1
  | x x => exact (gateSectors hl ht x s).2.2
  | rx x => exact echoSector hl ht x s
  | unit =>
    simp only [TargetWord.emit, TargetWord.matrix, block, ite_self]
    exact Sector.one t s
  | seq u v a b =>
    by_cases h : live l s <;>
      simpa only [TargetWord.emit, TargetWord.matrix, block, h, if_true, if_false, mul_one]
        using a.mul b

/-- The matrix of a primitive list. A basis column selects one output. -/
def denote (u : Circuit I) : Matrix (Bits I) (Bits I) ℂ :=
  fun i j => runCircuit u (fun k => if k = j then 1 else 0) i

def activeRow (t : I) (i : Fin 2) : Bits I := update (fun _ => 1) t i

theorem activeEntry (hl : l.Nodup) (ht : t ∉ l) (w : TargetWord) (i j : Fin 2) :
    denote (w.compile l t) (activeRow t i) (activeRow t j) = w.matrix i j := by
  have on : live l (fun _ => 1) := fun _ _ => rfl
  have inj (a b : Fin 2) : activeRow t a = activeRow t b ↔ a = b :=
    ⟨fun e => by simpa [activeRow] using congrFun e t, fun e => e ▸ rfl⟩
  rw [denote]
  change runCircuit (w.compile l t) _ (update (fun _ => 1) t i) = _
  rw [eval_compile hl ht w (fun _ => 1), block, if_pos on]
  unfold activeRow at inj ⊢
  simp only [act, Function.update_self, Function.update_idem, inj]
  fin_cases j <;> simp

/-- Delorme 3.33 on any set of named wires. -/
theorem theorem3_33_compiled (hl : l.Nodup) (ht : t ∉ l) (u v : TargetWord)
    (h : denote (u.compile l t) = denote (v.compile l t)) :
    Derivable (u.compile l t) (v.compile l t) := by
  apply theorem3_33 l t hl ht u v
  apply TargetWord.controlled_iff.mpr
  apply Matrix.ext
  intro i j
  rw [← activeEntry hl ht u, ← activeEntry hl ht v, h]

/-- The order in Definition 3.9, with exactly n controls and one target. -/
def ordered (n : ℕ) (u : TargetWord) : Circuit (Fin (n+1)) :=
  u.compile (controlWires n) (Fin.last n)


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

/-- Entrywise agreement, including the inactive identity and the two off-block regions. -/
theorem denote_ordered_level (n : ℕ) (u : TargetWord) :
    denote (ordered n u) = QCert.ofMat (d:= 2) (k:= n+1) (QCert.levelMat (activeIndex n) u.matrix) := by
  let t := Fin.last n
  have hl := controlWires_nodup n
  have ht : t ∉ controlWires n := last_not_control n
  apply Matrix.ext
  intro s r
  change denote (u.compile (controlWires n) t) s r = QCert.levelMat (activeIndex n) u.matrix (finFunctionFinEquiv s) (finFunctionFinEquiv r)
  by_cases on : live (controlWires n) s
  · obtain ⟨i, rfl⟩ : ∃ i, s = activeRow t i := ⟨_, (activeRow_of_live n s on).symm⟩
    by_cases out : ∃ j, r = activeRow t j
    · obtain ⟨j, rfl⟩ := out
      exact (activeEntry hl ht u i j).trans (QCert.levelMat_apply_apply (activeIndex_inj n) u.matrix i j).symm
    · have off : ∀ j, activeIndex n j ≠ finFunctionFinEquiv r := fun j e => out ⟨j, (finFunctionFinEquiv.injective e).symm⟩
      have neq (j : Fin 2) : activeRow t j ≠ r := fun e => out ⟨j, e.symm⟩
      rw [QCert.levelMat_apply_of_right _ _ off, Matrix.one_apply, if_neg (show finFunctionFinEquiv (activeRow t i) ≠ finFunctionFinEquiv r from off i)]
      rw [denote, (eval_compile hl ht u _).apply, block, if_pos on]
      unfold activeRow at neq ⊢
      simp only [act,Function.update_idem,if_neg (neq _),mul_zero,add_zero]
  · have off : ∀ j, activeIndex n j ≠ finFunctionFinEquiv s := by
      intro j e
      have eq : activeRow t j = s := finFunctionFinEquiv.injective e
      apply on
      intro k hk
      have kt : k ≠ t := by rintro rfl; exact ht hk
      rw [← eq, activeRow, Function.update_of_ne kt]
    rw [QCert.levelMat_apply_of_left _ off, Matrix.one_apply, denote, (eval_compile hl ht u _).apply,
      block, if_neg on, act_one]
    by_cases e : s = r <;> simp [e]

/-- Delorme, Theorem 3.33. Equality of the actual primitive-circuit matrices
gives a derivation on the same wires from the ten schemas and wire laws. -/
theorem theorem3_33_exact (n : ℕ) (u v : TargetWord)
    (h : denote (ordered n u) = denote (ordered n v)) :
    Derivable (ordered n u) (ordered n v) := by
  rw [denote_ordered_level, denote_ordered_level] at h
  apply theorem3_33_fin
  exact TargetWord.controlled_iff.mpr (QCert.ofMat_level_injective (activeIndex_inj n) h)

end Delorme
