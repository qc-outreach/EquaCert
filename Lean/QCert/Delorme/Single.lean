import QCert.Delorme.One

/-!
# Single-qubit completeness

Derive fusion from the Euler rule and the full turn. Normalize simultaneously
in the circuit monoid and in matrices. The identity test avoids any assumption
of uniqueness of Euler angles, including at the poles.
-/

noncomputable section
namespace Delorme
open scoped Real

variable {G : Type} [Monoid G]

@[simp] theorem pGate_zero : pGate 0 = 1 := by simp [pGate]

@[simp] theorem zGate_zero : zGate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zGate, Matrix.one_apply]

@[simp] theorem xGate_zero : xGate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [xGate, Matrix.one_apply]

theorem pGate_add (a b : ℝ) : pGate a * pGate b = pGate (a + b) := by
  rw [pGate, pGate, pGate, smul_mul_assoc, one_mul, smul_smul, cis_add]

theorem pGate_comm (a : ℝ) (m : Mat₂) : Commute (pGate a) m := by
  show pGate a * m = m * pGate a
  rw [pGate, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

theorem zGate_add (a b : ℝ) : zGate a * zGate b = zGate (a + b) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [zGate, Matrix.mul_apply, Fin.sum_univ_two, cis_add]

theorem xGate_basis (a : ℝ) : xGate a = hadamard * zGate a * hadamard := by
  rw [mul_assoc]
  exact realComplex.basis a

theorem hadamard_self : hadamard * hadamard = 1 := by
  simpa only [xGate_zero, zGate_zero, mul_one] using (xGate_basis 0).symm

theorem zGate_basis (a : ℝ) : zGate a = hadamard * xGate a * hadamard := by
  rw [xGate_basis, ← mul_assoc, ← mul_assoc, hadamard_self, one_mul,
    mul_assoc, hadamard_self, mul_one]

theorem xGate_add (a b : ℝ) : xGate a * xGate b = xGate (a + b) := by
  rw [xGate_basis, xGate_basis, xGate_basis, ← mul_assoc, ← mul_assoc,
    mul_assoc _ hadamard hadamard, hadamard_self, mul_one, mul_assoc _ (zGate a),
    zGate_add]

private theorem cancel_inner {a b c d : G} (h : b * c = 1) (k : a * d = 1) :
    (a * b) * (c * d) = 1 := by
  rw [← mul_assoc, mul_assoc a b c, h, mul_one, k]

theorem word_inverse (A : Triple G) {u m} (w : Word A u m) :
    ∃ v n, Word A v n ∧ m * n = 1 ∧ n * m = 1 := by
  induction w with
  | unit => exact ⟨_, _, .unit, one_mul _, one_mul _⟩
  | p a => exact ⟨_, _, .p (-a), by simp [pGate_add], by simp [pGate_add]⟩
  | z a => exact ⟨_, _, .z (-a), by simp [zGate_add], by simp [zGate_add]⟩
  | x a => exact ⟨_, _, .x (-a), by simp [xGate_add], by simp [xGate_add]⟩
  | mul _ _ i j =>
    obtain ⟨_, _, hi, ri, li⟩ := i
    obtain ⟨_, _, hj, rj, lj⟩ := j
    exact ⟨_, _, .mul hj hi, cancel_inner rj ri,
      cancel_inner li lj⟩

private def gates : Triple Mat₂ := ⟨pGate, zGate, xGate⟩

private theorem gate_rules : SingleRules gates where
  pTurn := by simp [gates, pGate]
  pAdd := pGate_add
  pz := fun a b => pGate_comm a (zGate b)
  px := fun a b => pGate_comm a (xGate b)
  zTurn := by
    change zGate (2 * π) = 1
    rw [← zGate_zero]
    simp [zGate]
  basis := ⟨hadamard, hadamard_self, xGate_basis⟩
  convert := by
    intro a b c
    simpa only [gates, pGate, smul_mul_assoc, one_mul] using euler_sound a b c

private theorem periodic_unit (f : ℝ → G) (turn : f (2 * π) = 1)
    (add : ∀ a b, f a * f b = f (a + b)) {a : ℝ} (h : cis a = 1) : f a = 1 := by
  have move (t : ℝ) (n : ℕ) : f (turns n t) = f t := by
    induction n with
    | zero => rw [turn_zero]
    | succ n ih => rw [turn_next, ← two_mul, ← add, turn, mul_one, ih]
  have e := representatives a (2 * π) (h.trans cis_two_pi.symm)
  rw [← move a (leftTurns a (2 * π)), e, move, turn]

namespace SingleRules

variable {A : Triple G} (r : SingleRules A)
include r

theorem xTurn : A.x (2 * π) = 1 := by
  obtain ⟨h, hh, hx⟩ := r.basis
  rw [hx, r.zTurn, mul_one, hh]

/-- Compare the two Euler conversions with middle label a full turn. -/
theorem xAdd (a b : ℝ) : A.x a * A.x b = A.x (a + b) := by
  have l := r.convert a (2 * π) b
  have k := r.convert (a + b) (2 * π) (2 * π)
  dsimp only at l k
  rw [euler_canonical, r.zTurn, mul_one] at l
  rw [r.zTurn, r.xTurn, mul_one, mul_one] at k
  exact l.trans k.symm

theorem zAdd (a b : ℝ) : A.z a * A.z b = A.z (a + b) := by
  obtain ⟨h, hh, hx⟩ := r.basis
  have hz (t : ℝ) : A.z t = h * A.x t * h := by
    rw [hx, ← mul_assoc, ← mul_assoc, hh, one_mul, mul_assoc, hh, mul_one]
  rw [hz, hz b, hz (a + b), ← mul_assoc, ← mul_assoc, mul_assoc _ h h, hh,
    mul_one, mul_assoc _ (A.x a), r.xAdd]

theorem pUnit {a : ℝ} (h : cis a = 1) : A.p a = 1 := periodic_unit _ r.pTurn r.pAdd h

theorem xUnit {a : ℝ} (h : cis a = 1) : A.x a = 1 := periodic_unit _ r.xTurn r.xAdd h

theorem zUnit {a : ℝ} (h : cis a = 1) : A.z a = 1 := periodic_unit _ r.zTurn r.zAdd h

end SingleRules

private def Normal (A : Triple G) (u : G) : Prop :=
  ∃ s a b c, u = A.p s * A.z a * A.x b * A.z c

private theorem normal (A : Triple G) (r : SingleRules A) {u m} (w : Word A u m) :
    Normal A u := by
  have step : ∀ v, Normal A v → Normal A (u * v) := by
    induction w with
    | unit => intro v hv; rwa [one_mul]
    | mul _ _ i j => intro v hv; rw [mul_assoc]; exact i _ (j _ hv)
    | p t =>
      rintro _ ⟨s, a, b, c, rfl⟩
      exact ⟨t + s, a, b, c, by simp only [← mul_assoc, r.pAdd]⟩
    | z t =>
      rintro _ ⟨s, a, b, c, rfl⟩
      refine ⟨s, t + a, b, c, ?_⟩
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, (r.pz s t).symm.eq,
        mul_assoc _ (A.z t), r.zAdd]
    | x t =>
      rintro _ ⟨s, a, b, c, rfl⟩
      let q := euler t a b
      refine ⟨s + q.1, q.2.1, q.2.2.1, q.2.2.2 + c, ?_⟩
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, (r.px s t).symm.eq,
        mul_assoc _ (A.x t), mul_assoc _ (A.x t * A.z a), r.convert]
      simp only [q, ← mul_assoc, ← r.zAdd, ← r.pAdd]
  have id : Normal A 1 :=
    ⟨_, _, _, _, by rw [r.pTurn, r.zTurn, r.xTurn, one_mul, one_mul, one_mul]⟩
  simpa only [mul_one] using step 1 id

private theorem matrix_word (A : Triple G) {u m} (w : Word A u m) : Word gates m m := by
  induction w with
  | unit => exact .unit
  | p a => exact .p a
  | z a => exact .z a
  | x a => exact .x a
  | mul _ _ i j => exact .mul i j

theorem zxz (A : Triple G) {u m} (w : Word A u m) :
    ∃ s a b c, m = pGate s * zGate a * xGate b * zGate c :=
  normal gates gate_rules (matrix_word A w)

private def swapBasis : Mat₂ →* Mat₂ where
  toFun m := hadamard * m * hadamard
  map_one' := by rw [mul_one, hadamard_self]
  map_mul' m n := by
    rw [← mul_assoc (hadamard * m * hadamard) _ hadamard,
      ← mul_assoc (hadamard * m * hadamard), mul_assoc _ hadamard hadamard,
      hadamard_self, mul_one, mul_assoc hadamard m n]

private theorem swap_p (a : ℝ) : swapBasis (pGate a) = pGate a := by
  change hadamard * pGate a * hadamard = pGate a
  rw [(pGate_comm a hadamard).symm.eq, mul_assoc, hadamard_self, mul_one]

private theorem swap_x (a : ℝ) : swapBasis (xGate a) = zGate a := (zGate_basis a).symm

private theorem swap_z (a : ℝ) : swapBasis (zGate a) = xGate a := (xGate_basis a).symm

theorem xzx (A : Triple G) {u m} (w : Word A u m) :
    ∃ s a b c, m = pGate s * xGate a * zGate b * xGate c := by
  have swapped : Word gates (swapBasis m) (swapBasis m) := by
    induction w with
    | unit => rw [map_one]; exact .unit
    | p a => rw [swap_p]; exact .p a
    | z a => rw [swap_z]; exact .x a
    | x a => rw [swap_x]; exact .z a
    | mul _ _ i j => rw [map_mul]; exact .mul i j
  obtain ⟨s, a, b, c, h⟩ := zxz gates swapped
  refine ⟨s, a, b, c, ?_⟩
  have hh : swapBasis (swapBasis m) = m := by
    change hadamard * (hadamard * m * hadamard) * hadamard = m
    rw [← mul_assoc, ← mul_assoc, hadamard_self, one_mul,
      mul_assoc, hadamard_self, mul_one]
  simpa only [hh, map_mul, swap_p, swap_z, swap_x] using congrArg swapBasis h

/-- Product normalization keeps the labels in the derivation and matrix equal. -/
private def paired (A : Triple G) : Triple (G × Mat₂) where
  p a := (A.p a, pGate a)
  z a := (A.z a, zGate a)
  x a := (A.x a, xGate a)

private theorem paired_rules (A : Triple G) (r : SingleRules A) : SingleRules (paired A) where
  pTurn := Prod.ext r.pTurn gate_rules.pTurn
  pAdd a b := Prod.ext (r.pAdd a b) (gate_rules.pAdd a b)
  pz a b := Prod.ext (r.pz a b).eq (gate_rules.pz a b).eq
  px a b := Prod.ext (r.px a b).eq (gate_rules.px a b).eq
  zTurn := Prod.ext r.zTurn gate_rules.zTurn
  basis := by
    obtain ⟨h, hh, hx⟩ := r.basis
    exact ⟨(h, hadamard), Prod.ext hh hadamard_self,
      fun a => Prod.ext (hx a) (xGate_basis a)⟩
  convert a b c := Prod.ext (r.convert a b c) (gate_rules.convert a b c)

private theorem paired_word (A : Triple G) {u m} (w : Word A u m) :
    Word (paired A) (u, m) m := by
  induction w with
  | unit => exact .unit
  | p a => exact .p a
  | z a => exact .z a
  | x a => exact .x a
  | mul _ _ i j => exact .mul i j

private theorem detect {s a b c : ℝ} (h : pGate s * zGate a * xGate b * zGate c = 1) :
    cis s = 1 ∧ cis b = 1 ∧ cis (a + c) = 1 := by
  have off := congrArg (fun m : Mat₂ => m 0 1) h
  simp [pGate, smul_mul_assoc, zGate, xGate, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply, sub_eq_zero] at off
  have hb : cis b = 1 := by symm; exact off
  have hx : xGate b = 1 := gate_rules.xUnit hb
  rw [hx, mul_one, mul_assoc, zGate_add, pGate, smul_mul_assoc, one_mul] at h
  have top := congrArg (fun m : Mat₂ => m 0 0) h
  have bot := congrArg (fun m : Mat₂ => m 1 1) h
  simp [zGate] at top
  simp [zGate, top] at bot
  exact ⟨top, hb, bot⟩

private theorem reflect_one (A : Triple G) (r : SingleRules A) {u} (w : Word A u 1) :
    u = 1 := by
  obtain ⟨s, a, b, c, nf⟩ := normal _ (paired_rules A r) (paired_word A w)
  have he : pGate s * zGate a * xGate b * zGate c = 1 := congrArg Prod.snd nf.symm
  have hu : u = A.p s * A.z a * A.x b * A.z c := congrArg Prod.fst nf
  obtain ⟨hs, hb, hz⟩ := detect he
  rw [hu, r.pUnit hs, one_mul, r.xUnit hb, mul_one, r.zAdd, r.zUnit hz]

/-- Equality of one-qubit matrices implies equality of the original words. -/
theorem single (A : Triple G) (r : SingleRules A) : Faithful A := by
  intro u v m wu wv
  obtain ⟨t, n, wt, hr, hl⟩ := word_inverse A wv
  have h := wu.mul wt
  have k := wt.mul wv
  rw [hr] at h
  rw [hl] at k
  calc
    u = u * (t * v) := by rw [reflect_one A r k, mul_one]
    _ = v := by rw [← mul_assoc, reflect_one A r h, one_mul]

end Delorme
