import QCert.Delorme.Gates

/-!
The scalar and both complex coordinates of Delorme's Euler conversion.
The branch at each pole avoids taking the phase of a vanishing coordinate.
-/

noncomputable section

namespace Delorme

open scoped Real ComplexConjugate Classical

private theorem recover (z : ℂ) : (‖z‖ : ℂ) * cis z.arg = z :=
  Complex.norm_mul_exp_arg_mul_I z

private theorem unit_recover (z : ℂ) (h : ‖z‖ ^ 2 = 1) : cis z.arg = z := by
  have hn : ‖z‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg z), h, Real.sqrt_one]
  simpa only [hn, Complex.ofReal_one, one_mul] using recover z

/-- Multiplication by the positive real ‖v‖ changes the argument's input to
the unit complex number with coordinates (‖u‖, ‖v‖). -/
private theorem radial (u v : ℂ) (hv : v ≠ 0) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    Real.cos (Complex.I + (‖u / v‖ : ℂ)).arg = ‖u‖ ∧
    Real.sin (Complex.I + (‖u / v‖ : ℂ)).arg = ‖v‖ := by
  let z : ℂ := (‖u‖ : ℂ) + (‖v‖ : ℂ) * Complex.I
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [Complex.norm_add_mul_I, h, Real.sqrt_one]
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have scale : (‖v‖ : ℂ) * (Complex.I + (‖u / v‖ : ℂ)) = z := by
    rw [mul_add, ← Complex.ofReal_mul, norm_div, mul_comm ‖v‖ (‖u‖ / ‖v‖),
        div_mul_cancel₀ _ hvp.ne']
    exact add_comm _ _
  have angle : (Complex.I + (‖u / v‖ : ℂ)).arg = z.arg := by
    rw [← Complex.arg_real_mul _ hvp, scale]
  rw [angle]
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hz, one_mul] at hc hs
  exact ⟨hc.trans (by simp [z]), hs.trans (by simp [z])⟩

/-- The unreduced coordinates reconstruct the scalar and both polar
factors. In particular the scalar is computed before taking residues. -/
theorem polar (p : ℝ) (u v : ℂ) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    let (s, i, j, k) := raw p u v
    s + (i + j + k) / 2 = p ∧
    (Real.cos (j / 2) : ℂ) * cis ((i + k) / 2) = u ∧
    (Real.sin (j / 2) : ℂ) * cis ((i - k) / 2) = v := by
  by_cases hv : v = 0
  · subst v
    have hu := unit_recover u (by simpa using h)
    simp only [raw, if_true]
    refine ⟨by ring, ?_, ?_⟩
    · rw [show (2 * u.arg + 0) / 2 = u.arg by ring, hu]
      simp
    · simp
  by_cases hu : u = 0
  · subst u
    have hv' := unit_recover v (by simpa using h)
    simp only [raw, if_neg hv, if_true]
    refine ⟨by ring, ?_, ?_⟩
    · simp [Real.cos_pi_div_two]
    · rw [show (2 * v.arg - 0) / 2 = v.arg by ring, hv']
      simp [Real.sin_pi_div_two]
  obtain ⟨hc, hs⟩ := radial u v hv h
  simp only [raw, if_neg hv, if_neg hu]
  refine ⟨by ring, ?_, ?_⟩
  · rw [show (u.arg + v.arg + (u.arg - v.arg)) / 2 = u.arg by ring,
        show 2 * (Complex.I + (‖u / v‖ : ℂ)).arg / 2 =
          (Complex.I + (‖u / v‖ : ℂ)).arg by ring, hc]
    exact recover u
  · rw [show (u.arg + v.arg - (u.arg - v.arg)) / 2 = v.arg by ring,
        show 2 * (Complex.I + (‖u / v‖ : ℂ)).arg / 2 =
          (Complex.I + (‖u / v‖ : ℂ)).arg by ring, hs]
    exact recover v

private theorem flip_arg {z : ℂ} (hz : z ≠ 0) : cis (-z).arg = -cis z.arg := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  apply mul_left_cancel₀ hn
  rw [mul_neg, recover z]
  simpa only [norm_neg] using recover (-z)

private theorem flip_scalar (p : ℝ) {z : ℂ} (hz : z ≠ 0) :
    cis (p - z.arg) = cis (p + π - (-z).arg) := by
  simp only [cis_sub, cis_add, cis_pi, flip_arg hz, map_neg]
  ring

private theorem flip_double {z : ℂ} (hz : z ≠ 0) :
    cis (2 * z.arg) = cis (2 * (-z).arg) := by
  simp only [two_mul, cis_add, flip_arg hz]
  ring

/-- A common sign change and the compensating scalar π leave the
normalized output unchanged, including when either coordinate vanishes. -/
theorem polar_neg (p : ℝ) (u v : ℂ) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    normalize (raw p u v) = normalize (raw (p + π) (-u) (-v)) := by
  by_cases hv : v = 0
  · subst v
    have hu : u ≠ 0 := by
      intro hu
      simp [hu] at h
    simp only [raw, neg_zero, if_true]
    exact normalize_eq (flip_scalar p hu) (flip_double hu) rfl rfl
  have hv' : -v ≠ 0 := neg_ne_zero.mpr hv
  by_cases hu : u = 0
  · subst u
    simp only [raw, neg_zero, if_neg hv, if_neg hv', if_true]
    refine normalize_eq ?_ (flip_double hv) rfl rfl
    rw [cis_sub (p - v.arg), cis_sub (p + π - (-v).arg), flip_scalar p hv]
  have hu' : -u ≠ 0 := neg_ne_zero.mpr hu
  have ratio : ‖-u / -v‖ = ‖u / v‖ := by simp only [norm_div, norm_neg]
  simp only [raw, if_neg hv, if_neg hu, if_neg hv', if_neg hu', ratio]
  refine normalize_eq ?_ ?_ rfl ?_
  · rw [cis_sub (p - u.arg), cis_sub (p + π - (-u).arg), flip_scalar p hu]
  · simp only [cis_add, flip_arg hu, flip_arg hv]
    ring
  · simp only [cis_sub, flip_arg hu, flip_arg hv, map_neg]
    ring

end Delorme
