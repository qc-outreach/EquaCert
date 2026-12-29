import QCert.Delorme.Single

/-!
# Adding one control

The first component of each product is the circuit in the ambient monoid.
The other two components are the matrices seen with the new control off
and on. Compressing in this product keeps both projections exact, even
when the ambient monoid admits extra equations.
-/

noncomputable section
namespace Delorme
open scoped Real

variable {G : Type} [Monoid G] {U V : Triple G} {g : ℝ → G}

namespace ControlPair

private abbrev D (G : Type) := G × Mat₂ × Mat₂

private def flip (m : Mat₂) : Mat₂ := xGate π * m * xGate π
private def pl (b : G) (m : Mat₂) : D G := (b, m, m)
private def par (b : G) (m : Mat₂) : D G := (b, m, flip m)
private def gd (g : ℝ → G) (a : ℝ) : D G := (g a, 1, pGate a)

private theorem pauli : xGate π = !![(0 : ℂ), 1; 1, 0] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [xGate]

private theorem xx : xGate π * xGate π = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

private theorem flip_mul (m n : Mat₂) : flip (m * n) = flip m * flip n := by
  simp only [flip, mul_assoc]
  rw [← mul_assoc (xGate π) (xGate π), xx, one_mul]

private theorem flip_one : flip 1 = 1 := by rw [flip, mul_one, xx]

private theorem pl_mul (b c : G) (m n : Mat₂) : pl (b * c) (m * n) = pl b m * pl c n := rfl
private theorem par_mul (b c : G) (m n : Mat₂) : par (b * c) (m * n) = par b m * par c n := by
  unfold par
  rw [flip_mul]
  rfl

private theorem flip_z (a : ℝ) : flip (zGate a) = !![cis a, 0; 0, 1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [flip, zGate, pauli, Matrix.mul_apply, Fin.sum_univ_two]

private theorem z_comm (r : PairRules U V g) (a b : ℝ) :
    Commute (par (V.z a) (zGate a)) (pl (U.z b) (zGate b)) := by
  refine Prod.ext (r.zz a b).eq (Prod.ext ?_ ?_)
  · change zGate a * zGate b = zGate b * zGate a
    rw [zGate_add, zGate_add, add_comm]
  · change flip (zGate a) * zGate b = zGate b * flip (zGate a)
    rw [flip_z]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [zGate, Matrix.mul_apply, Fin.sum_univ_two]

private theorem split_sign (a t : ℝ) (e : zGate t = pGate a * flip (zGate t)) :
    (cis a = cis 0 ∧ cis t = cis 0) ∨ (cis a = cis π ∧ cis t = cis π) := by
  rw [pGate, smul_mul_assoc, one_mul, flip_z] at e
  have top : 1 = cis a * cis t := congrArg (fun m : Mat₂ => m 0 0) e
  have bot : cis t = cis a * 1 := congrArg (fun m : Mat₂ => m 1 1) e
  rw [mul_one] at bot
  rw [← bot] at top
  have sq : cis t * cis t = 1 := top.symm
  cases h : rootSign t with
  | false => exact Or.inl ⟨bot.symm.trans (root_pos _ sq h), root_pos _ sq h⟩
  | true => exact Or.inr ⟨bot.symm.trans (root_neg _ sq h), root_neg _ sq h⟩

private theorem guard_mul (r : PairRules U V g) (a b : ℝ) :
    gd g a * gd g b = gd g (a + b) := by
  change (g a * g b, (1 : Mat₂) * 1, pGate a * pGate b) = _
  rw [r.gAdd, one_mul, pGate_add]
  rfl

private theorem guard_plain (r : PairRules U V g) {b m} (w : Word U b m) (a : ℝ) :
    Commute (gd g a) (pl b m) := by
  refine Prod.ext (r.gu w a).eq (Prod.ext ?_ (pGate_comm a m).eq)
  exact (one_mul m).trans (mul_one m).symm

private theorem guard_parity (r : PairRules U V g) {b m} (w : Word V b m) (a : ℝ) :
    Commute (gd g a) (par b m) := by
  refine Prod.ext (r.gv w a).eq (Prod.ext ?_ (pGate_comm a (flip m)).eq)
  exact (one_mul m).trans (mul_one m).symm

private theorem par_p (r : PairRules U V g) (a : ℝ) :
    par (V.p a) (pGate a) = pl (U.p a) (pGate a) := by
  unfold par pl flip
  rw [r.vp, (pGate_comm _ _).symm.eq, mul_assoc, xx, mul_one]

private theorem par_x (r : PairRules U V g) (a : ℝ) :
    par (V.x a) (xGate a) = pl (U.x a) (xGate a) := by
  unfold par pl flip
  rw [r.vx, xGate_add, add_comm, ← xGate_add, mul_assoc, xx, mul_one]

private theorem p_comm (r : PairRules U V g) (a b : ℝ) :
    Commute (par (V.z a) (zGate a)) (pl (U.p b) (pGate b)) := by
  rw [← par_p r]
  change par (V.z a) (zGate a) * par (V.p b) (pGate b) =
    par (V.p b) (pGate b) * par (V.z a) (zGate a)
  rw [← par_mul, ← par_mul, (pGate_comm b _).symm.eq]
  have h : V.z a * V.p b = V.p b * V.z a := by
    apply r.parity ((Word.z a).mul (.p b))
    rw [(pGate_comm b _).symm.eq]
    exact (Word.p b).mul (.z a)
  rw [h]

/-- A single diagonal parity factor between two plain words. -/
private def Sandwich (U V : Triple G) (d : D G) : Prop :=
  ∃ b m t c n, Word U b m ∧ Word U c n ∧
    d = pl b m * (par (V.z t) (zGate t) * pl c n)

private def ABC (U V : Triple G) (g : ℝ → G) (d : D G) : Prop :=
  ∃ a s, Sandwich U V s ∧ d = gd g a * s

private theorem as_parity (r : PairRules U V g) {v m} (w : Word V v m) :
    Sandwich U V (par v m) := by
  obtain ⟨s, a, b, c, hm⟩ := xzx V w
  subst m
  have hv : v = V.p s * V.x a * V.z b * V.x c :=
    r.parity w ((((Word.p s).mul (.x a)).mul (.z b)).mul (.x c))
  refine ⟨_, _, b, _, _, (Word.p s).mul (.x a), .x c, ?_⟩
  rw [hv, par_mul, par_mul, par_mul, par_p r, par_x r, par_x r, pl_mul, mul_assoc]

private theorem absorb {u m v n d} (l : Word U u m) (h : Sandwich U V d) (k : Word U v n) :
    Sandwich U V (pl u m * (d * pl v n)) := by
  obtain ⟨b, q, t, c, p, wb, wc, rfl⟩ := h
  refine ⟨_, _, t, _, _, l.mul wb, wc.mul k, ?_⟩
  simp only [pl_mul, mul_assoc]

/-- Pull the scalar and both outer Zs away from the centre. This leaves an
X which can be treated as a parity gate, so all three factors fuse. -/
private theorem middle (r : PairRules U V g) {u m v n} (w : Word U u m)
    (k : Word U v n) (q t : ℝ) :
    Sandwich U V (par (V.z q) (zGate q) * (pl u m * (par (V.z t) (zGate t) * pl v n))) := by
  obtain ⟨s, a, b, c, hm⟩ := zxz U w
  subst m
  have hu : u = U.p s * U.z a * U.x b * U.z c :=
    r.plain w ((((Word.p s).mul (.z a)).mul (.x b)).mul (.z c))
  have mid := as_parity r (((Word.z q).mul (.x b)).mul (.z t))
  have result := absorb ((Word.p s).mul (.z a)) mid ((Word.z c).mul k)
  rw [hu]
  simp only [pl_mul, par_mul, mul_assoc] at result ⊢
  rw [(p_comm r q s).left_comm, (z_comm r q a).left_comm, ← par_x r,
      (z_comm r t c).symm.left_comm]
  exact result

private theorem put_plain (r : PairRules U V g) {u m d} (w : Word U u m) (h : ABC U V g d) :
    ABC U V g (pl u m * d) := by
  obtain ⟨a, s, ⟨b, q, t, c, p, wb, wc, rfl⟩, rfl⟩ := h
  rw [(guard_plain r w a).symm.left_comm]
  refine ⟨a, _, ⟨_, _, t, _, _, w.mul wb, wc, ?_⟩, rfl⟩
  rw [pl_mul, mul_assoc]

private theorem put_z (r : PairRules U V g) (q : ℝ) {d} (h : ABC U V g d) :
    ABC U V g (par (V.z q) (zGate q) * d) := by
  obtain ⟨a, s, ⟨b, m, t, c, n, wb, wc, rfl⟩, rfl⟩ := h
  rw [(guard_parity r (.z q) a).symm.left_comm]
  exact ⟨a, _, middle r wb wc q t, rfl⟩

private theorem prepend (r : PairRules U V g) {u m n} (w : Sectors U V g u m n) :
    ∀ {d}, ABC U V g d → ABC U V g ((u, m, n) * d) := by
  induction w with
  | unit =>
    intro d h
    change ABC U V g (1 * d)
    rwa [one_mul]
  | plain w => exact fun h => put_plain r w h
  | @parity v m w =>
    intro d h
    change ABC U V g (par v m * d)
    obtain ⟨b, q, t, c, p, wb, wc, eq⟩ := as_parity r w
    rw [eq, mul_assoc, mul_assoc]
    exact put_plain r wb (put_z r t (put_plain r wc h))
  | guard a =>
    intro d h
    obtain ⟨b, s, mid, rfl⟩ := h
    exact ⟨a + b, s, mid, (mul_assoc (gd g a) (gd g b) s).symm.trans
      (congrArg (· * s) (guard_mul r a b))⟩
  | @mul u v m n p q _ _ l k =>
    intro d h
    change ABC U V g (((u, m, n) * (v, p, q)) * d)
    rw [mul_assoc]
    exact l (k h)

private theorem compress (r : PairRules U V g) {u m n} (w : Sectors U V g u m n) :
    ABC U V g (u, m, n) := by
  have vz : V.z 0 = 1 := r.parity (.z 0) (by rw [zGate_zero]; exact .unit)
  have init : ABC U V g 1 := by
    refine ⟨0, 1, ⟨_, _, 0, _, _, .unit, .unit, ?_⟩, ?_⟩
    · have hp : pl (1 : G) 1 = 1 := rfl
      rw [hp, one_mul, mul_one, par, vz, zGate_zero, flip_one]
      rfl
    · rw [mul_one, gd, r.gZero, pGate_zero]
      rfl
  simpa only [mul_one] using prepend r w init

private theorem same_z {T : Triple G} (f : Faithful T) {a b : ℝ} (h : cis a = cis b) :
    T.z a = T.z b := by
  have eq : zGate a = zGate b := by unfold zGate; rw [h]
  exact f (.z a) (by rw [eq]; exact .z b)

private theorem sign_correction (r : PairRules U V g) (a t : ℝ)
    (e : zGate t = pGate a * flip (zGate t)) : g a * V.z t = U.z t := by
  rcases split_sign a t e with ⟨ha, ht⟩ | ⟨ha, ht⟩
  · have zero {T : Triple G} (f : Faithful T) : T.z 0 = 1 :=
      f (.z 0) (by rw [zGate_zero]; exact .unit)
    rw [r.gSame ha, r.gZero, same_z r.parity ht, same_z r.plain ht,
        zero r.parity, zero r.plain, one_mul]
  · rw [r.gSame ha, same_z r.parity ht, same_z r.plain ht, r.sign]

/-- Cancel the outer words in the two sector tests. Only the guard phase
and the central diagonal are left, so the two signs suffice. -/
private theorem kernel (r : PairRules U V g) {u} (w : Sectors U V g u 1 1) : u = 1 := by
  obtain ⟨a, s, ⟨b, m, t, c, n, wb, wc, rfl⟩, h⟩ := compress r w
  have circuit : u = g a * (b * (V.z t * c)) := congrArg Prod.fst h
  have low : 1 = (1 : Mat₂) * (m * (zGate t * n)) := congrArg (·.2.1) h
  have high : 1 = pGate a * (m * (flip (zGate t) * n)) := congrArg (·.2.2) h
  rw [one_mul] at low
  rw [(pGate_comm a m).left_comm, ← mul_assoc (pGate a)] at high
  have diag : zGate t = pGate a * flip (zGate t) := by
    obtain ⟨_, l, _, _, lm⟩ := word_inverse U wb
    obtain ⟨_, k, _, nk, _⟩ := word_inverse U wc
    have eq := congrArg (fun x => l * x * k) (low.symm.trans high)
    simpa only [← mul_assoc l m, lm, one_mul, mul_assoc, nk, mul_one] using eq
  have plain : b * (U.z t * c) = 1 :=
    r.plain (wb.mul ((Word.z t).mul wc)) (by rw [← low]; exact .unit)
  rw [circuit, (r.gu wb a).left_comm, ← mul_assoc (g a), sign_correction r a t diag, plain]

private theorem invert_product {a b c d : Mat₂} (h : b * c = 1) (k : a * d = 1) :
    a * b * (c * d) = 1 := by
  rw [mul_assoc, ← mul_assoc b, h, one_mul, k]

/-- Only the sector matrices need inverses. The ambient monoid need not
be a group or have a cancellation law. -/
private theorem inverse {u m n} (w : Sectors U V g u m n) :
    ∃ v p q, Sectors U V g v p q ∧ m * p = 1 ∧ n * q = 1 ∧ p * m = 1 ∧ q * n = 1 := by
  induction w with
  | unit => exact ⟨_, _, _, .unit, one_mul _, one_mul _, one_mul _, one_mul _⟩
  | plain w =>
    obtain ⟨_, _, k, l, h⟩ := word_inverse U w
    exact ⟨_, _, _, .plain k, l, l, h, h⟩
  | @parity u m w =>
    obtain ⟨v, p, k, l, h⟩ := word_inverse V w
    refine ⟨v, p, flip p, .parity k, l, ?_, h, ?_⟩
    · change flip m * flip p = 1
      rw [← flip_mul, l, flip_one]
    · change flip p * flip m = 1
      rw [← flip_mul, h, flip_one]
  | guard a =>
    exact ⟨_, _, _, .guard (-a), one_mul _, by simp [pGate_add], one_mul _, by simp [pGate_add]⟩
  | mul _ _ l k =>
    obtain ⟨_, _, _, x, lm, ln, ml, nl⟩ := l
    obtain ⟨_, _, _, y, kp, kq, pk, qk⟩ := k
    exact ⟨_, _, _, y.mul x, invert_product kp lm, invert_product kq ln,
      invert_product ml pk, invert_product nl qk⟩

end ControlPair

/-- Two circuits built from plain, parity and guard blocks are equal
whenever both control sectors agree exactly. -/
theorem pair (r : PairRules U V g) : Joint U V g := by
  intro u v m n x y
  obtain ⟨z, p, q, k, mp, nq, pm, qn⟩ := ControlPair.inverse y
  have left : u * z = 1 := ControlPair.kernel r (by
    have h := x.mul k
    rwa [mp, nq] at h)
  have right : z * v = 1 := ControlPair.kernel r (by
    have h := k.mul y
    rwa [pm, qn] at h)
  calc
    u = u * (z * v) := by rw [right, mul_one]
    _ = v := by rw [← mul_assoc, left, one_mul]

end Delorme
