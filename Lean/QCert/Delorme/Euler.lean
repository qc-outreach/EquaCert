import QCert.Delorme.Polar

/-!
# Exact Euler conversion for real angles

Definition 3.6 in Delorme, *Wielding Quantum Circuits*. After extracting
the scalar, the two sides of the Euler equation have a common description
by a pair of complex numbers. All matrix products are in input-first order.
-/

noncomputable section
namespace Delorme

open scoped Real ComplexConjugate
open Complex (I)

/-- The two intermediate coordinates, with half angles as arguments. -/
def eulerU (a b c : ℝ) : ℂ :=
  ((Real.cos b * Real.cos (a + c) : ℝ) : ℂ) +
    ((Real.sin b * Real.cos (a - c) : ℝ) : ℂ) * I

def eulerV (a b c : ℝ) : ℂ :=
  ((Real.cos b * Real.sin (a + c) : ℝ) : ℂ) +
    ((-(Real.sin b * Real.sin (a - c)) : ℝ) : ℂ) * I

def euler (a b c : ℝ) : Angles :=
  normalize (raw ((a + b + c) / 2)
    (eulerU (a / 2) (b / 2) (c / 2)) (eulerV (a / 2) (b / 2) (c / 2)))

theorem euler_mem (a b c : ℝ) :
    let q := euler a b c
    q.1 ∈ Set.Ico 0 (2 * π) ∧ q.2.1 ∈ Set.Ico 0 (2 * π) ∧
    q.2.2.1 ∈ Set.Ico 0 (2 * π) ∧ q.2.2.2 ∈ Set.Ico 0 (2 * π) :=
  ⟨reduce_mem _, reduce_mem _, reduce_mem _, reduce_mem _⟩

private theorem unit_pair (a b c : ℝ) :
    ‖eulerU a b c‖ ^ 2 + ‖eulerV a b c‖ ^ 2 = 1 := by
  simp only [eulerU, eulerV, Complex.sq_norm, Complex.normSq_add_mul_I]
  calc
    _ = Real.cos b ^ 2 * (Real.cos (a + c) ^ 2 + Real.sin (a + c) ^ 2) +
        Real.sin b ^ 2 * (Real.cos (a - c) ^ 2 + Real.sin (a - c) ^ 2) := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one,
                     Real.cos_sq_add_sin_sq]

private def pair (u v : ℂ) : Mat₂ :=
  !![conj u, -I * conj v; -I * v, u]

private def rotX (a : ℝ) : Mat₂ :=
  !![(Real.cos a : ℂ), -I * Real.sin a; -I * Real.sin a, (Real.cos a : ℂ)]

private def rotZ (a : ℝ) : Mat₂ :=
  !![cis (-a), 0; 0, cis a]

private theorem x_half (a : ℝ) : xGate a = cis (a / 2) • rotX (a / 2) := by
  have inv : cis (-(a / 2)) * cis (a / 2) = 1 := by
    rw [← cis_add, neg_add_cancel, cis_zero]
  have sq : cis a = cis (a / 2) * cis (a / 2) := by
    rw [← cis_add, add_halves]
  have d : (1 + cis a) / 2 = cis (a / 2) * Real.cos (a / 2) := by
    rw [← inv, sq]
    simp only [cis_eq, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have f : (1 - cis a) / 2 = cis (a / 2) * (-I * Real.sin (a / 2)) := by
    rw [← inv, sq]
    simp only [cis_eq, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  unfold xGate
  rw [d, f]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotX]

private theorem z_half (a : ℝ) : zGate a = cis (a / 2) • rotZ (a / 2) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [zGate, rotZ, ← cis_add, add_halves]

private theorem xzx_core (a b c : ℝ) :
    rotX a * rotZ b * rotX c = pair (eulerU a b c) (eulerV a b c) := by
  simp only [pair, eulerU, eulerV, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg,
    map_mul, map_add, map_sub, map_neg, Complex.conj_ofReal, Complex.conj_I]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX, rotZ, Matrix.mul_apply, Fin.sum_univ_two, cis_eq] <;>
    ring_nf <;> simp only [Complex.I_sq, Complex.I_pow_three] <;> ring

private theorem zxz_core (a b c : ℝ) :
    rotZ a * rotX b * rotZ c =
      pair ((Real.cos b : ℂ) * cis (a + c)) ((Real.sin b : ℂ) * cis (a - c)) := by
  simp only [pair, cis_add, cis_sub, map_mul, Complex.conj_ofReal]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX, rotZ, Matrix.mul_apply, Fin.sum_univ_two, cis_neg] <;> ring

private theorem triple (r s t : ℂ) (A B C : Mat₂) :
    (r • A) * (s • B) * (t • C) = (r * s * t) • (A * B * C) := by
  rw [smul_mul_assoc r A, mul_smul_comm s A, smul_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem xzx (a b c : ℝ) :
    xGate a * zGate b * xGate c =
      cis ((a + b + c) / 2) • pair (eulerU (a / 2) (b / 2) (c / 2))
        (eulerV (a / 2) (b / 2) (c / 2)) := by
  rw [x_half, z_half, x_half, triple, ← cis_add, ← cis_add,
      xzx_core, show a / 2 + b / 2 + c / 2 = (a + b + c) / 2 by ring]

private theorem zxz (s i j k : ℝ) :
    cis s • (zGate i * xGate j * zGate k) =
      cis (s + (i + j + k) / 2) •
        pair ((Real.cos (j / 2) : ℂ) * cis ((i + k) / 2))
             ((Real.sin (j / 2) : ℂ) * cis ((i - k) / 2)) := by
  rw [z_half, x_half, z_half, triple, smul_smul,
      zxz_core, cis_add s, ← cis_add (i / 2), ← cis_add (i / 2 + j / 2),
      show i / 2 + j / 2 + k / 2 = (i + j + k) / 2 by ring,
      show i / 2 + k / 2 = (i + k) / 2 by ring,
      show i / 2 - k / 2 = (i - k) / 2 by ring]

private def rhs (q : Angles) : Mat₂ :=
  cis q.1 • (zGate q.2.1 * xGate q.2.2.1 * zGate q.2.2.2)

private theorem rhs_normalize (q : Angles) : rhs (normalize q) = rhs q := by
  simp only [rhs, normalize, zGate, xGate, cis_reduce]

private theorem reconstruct (p : ℝ) (u v : ℂ) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    rhs (raw p u v) = cis p • pair u v := by
  have polar_eq := polar p u v h
  obtain ⟨s, i, j, k, hq⟩ : ∃ s i j k, raw p u v = (s, i, j, k) :=
    ⟨_, _, _, _, rfl⟩
  rw [hq] at polar_eq ⊢
  obtain ⟨hp, hu, hv⟩ := polar_eq
  exact (zxz s i j k).trans (by rw [hp, hu, hv])

/-- The Euler rule holds entry by entry with the displayed scalar. -/
theorem euler_sound (a b c : ℝ) :
    xGate a * zGate b * xGate c =
      cis (euler a b c).1 • (zGate (euler a b c).2.1 *
        xGate (euler a b c).2.2.1 * zGate (euler a b c).2.2.2) := by
  change _ = rhs (euler a b c)
  rw [xzx, euler, rhs_normalize, reconstruct _ _ _ (unit_pair _ _ _)]

/-- In the comparison used for Z fusion on page 69, shifting a half
turn through the common scalar negates both polar coordinates. -/
theorem euler_canonical (a b : ℝ) :
    euler a (2 * π) b = euler (a + b) (2 * π) (2 * π) := by
  have hu : eulerU ((a + b) / 2) π π = -eulerU (a / 2) π (b / 2) := by
    rw [add_div]
    simp [eulerU, Real.cos_add_pi]
  have hv : eulerV ((a + b) / 2) π π = -eulerV (a / 2) π (b / 2) := by
    rw [add_div]
    simp [eulerV, Real.sin_add_pi]
  unfold euler
  rw [show 2 * π / 2 = π by ring, hu, hv,
    show (a + b + 2 * π + 2 * π) / 2 = (a + 2 * π + b) / 2 + π by ring]
  exact polar_neg _ _ _ (unit_pair _ _ _)

end Delorme
