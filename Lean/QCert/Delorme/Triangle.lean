import QCert.Delorme.Layer

/-! Three-wire CX identities derived from the corresponding CZ equation. -/
namespace Delorme.Gates.Rules

variable {G I : Type} [Monoid G] {q : Gates I G} {a b t : I}

def Links (q : Gates I G) : Prop :=
  ∀ {a b t : I}, a ≠ b → a ≠ t → b ≠ t →
    wrap (q.c b t) (q.cz a t) = q.cz a b * q.cz a t

private theorem cancelInvolution {x y k : G} (kk : k * k = 1) (p : x * k = y * k) :
    x = y := by
  simpa only [mul_assoc, kk, mul_one] using congrArg (· * k) p

variable (r : q.Rules)
include r

/-- Orient both CZs toward the shared wire and change its basis. -/
theorem triangle (links : Links q) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) :
    wrap (q.c a b) (q.c b t) = q.c a t * q.c b t := by
  have p := links at'.symm bt.symm ab
  rw [r.orient bt, r.orient at'] at p
  have h := congrArg (wrap (q.h t)) p
  rw [wswap (r.ch a b t ab at' bt).symm, wmul (r.hhId t)] at h
  simpa only [cz, twice (r.hhId t)] using h

/-- The product on the right of the triangle equation is an involution. -/
theorem commonTarget (links : Links q) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) :
    Commute (q.c a t) (q.c b t) := by
  have p := wsq (r.csq ab) (r.csq bt)
  rw [r.triangle links ab at' bt] at p
  apply ofFix (r.csq at')
  apply cancelInvolution (r.csq bt)
  rw [wrap, mul_assoc (q.c a t * q.c b t), p, r.csq bt]

/-- Conjugate the triangle a second time and cancel its involutive factor. -/
theorem commonSource (links : Links q) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t) :
    Commute (q.c a b) (q.c a t) := by
  have tri := r.triangle links ab at' bt
  have p := congrArg (wrap (q.c a b)) tri
  rw [twice (r.csq ab), wmul (r.csq ab)] at p
  apply ofFix (r.csq ab)
  apply cancelInvolution (wsq (r.csq ab) (r.csq bt))
  rw [← p, tri, ← mul_assoc, r.csq at', one_mul]

end Delorme.Gates.Rules
