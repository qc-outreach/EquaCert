import QCert.Presentation

/-! Conjugation by an involution needs only a monoid. -/
namespace QCert.Control
variable {G : Type*} [Monoid G]

def wrap (c x : G) := c * x * c

section
variable {c x y : G}

theorem wmul (hc : c * c = 1) (x y : G) :
    wrap c (x * y) = wrap c x * wrap c y := by
  unfold wrap
  simp only [mul_assoc, ← mul_assoc c c, hc, one_mul]

theorem wone (hc : c * c = 1) : wrap c 1 = 1 := by rw [wrap, mul_one, hc]

theorem twice (hc : c * c = 1) (x : G) : wrap c (wrap c x) = x := by
  rw [wrap, wrap, ← mul_assoc, ← mul_assoc, hc, one_mul, mul_assoc, hc, mul_one]

theorem wfix (hc : c * c = 1) (h : Commute c x) : wrap c x = x := by
  rw [wrap, h.eq, mul_assoc, hc, mul_one]

theorem ofFix (hc : c * c = 1) (h : wrap c x = x) : Commute c x := by
  show c * x = x * c
  calc
    _ = wrap c x * c := by rw [wrap, mul_assoc (c * x), hc, mul_one]
    _ = _ := by rw [h]

theorem wcomm (hc : c * c = 1) (h : Commute x y) : Commute (wrap c x) (wrap c y) := by
  show _ * _ = _ * _
  rw [← wmul hc, ← wmul hc, h.eq]

theorem wpush (hc : c * c = 1) (h : Commute c x) (k : Commute x y) :
    Commute x (wrap c y) := by simpa only [wfix hc h] using wcomm hc k

theorem wsq (hc : c * c = 1) (hx : x * x = 1) : wrap c x * wrap c x = 1 := by
  rw [← wmul hc, hx, wone hc]

theorem wwrap (hc : c * c = 1) (x y : G) :
    wrap c (wrap x y) = wrap (wrap c x) (wrap c y) := by
  change wrap c (x * y * x) = wrap c x * wrap c y * wrap c x
  rw [wmul hc, wmul hc]

theorem wswap (h : Commute c x) (y : G) : wrap c (wrap x y) = wrap x (wrap c y) := by
  unfold wrap
  simp only [mul_assoc]
  rw [← mul_assoc c x, h.eq, mul_assoc, h.symm.eq]

end

end QCert.Control
