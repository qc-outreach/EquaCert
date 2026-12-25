import QCert.Circuit.Frame
import QCert.Circuit.Routing
import QCert.Circuit.Pullback

/-! Local verification of input-first actions against EquaCert's operator semantics. -/
namespace QCert.Routing

variable {Gate : ℕ → Type} {R : Type} [CommRing R] {d n m : ℕ}
abbrev RegisterActions (Gate : ℕ → Type) (R : Type) (d : ℕ) :=
  ∀ m, Actions Gate (Fin m) (Function.End (State d m → R))

/-- The gate cases suffice, with the unused wires fixed arbitrarily. -/
structure Agrees (A : RegisterActions Gate R d) (O : GateOps Gate R d) : Prop where
  scalar : ∀ {m} (g : Gate 0) (f : State d m → R) s, (A m).scalar g f s = O.scalar g * f s
  single : ∀ {m} (e : Frame d 1 m) (g : Gate 1) (f : State d m → R) s,
    (A m).single g (e.wire 0) f (e.put s) = pull (O.gate1 g) (f ∘ e.put) s
  pair : ∀ {m} (e : Frame d 2 m) (g : Gate 2) (f : State d m → R) s,
    (A m).pair g (e.wire 0) (e.wire 1) f (e.put s) = pull (O.gate2 g) (f ∘ e.put) s
  triple : ∀ {m} (e : Frame d 3 m) (g : Gate 3) (f : State d m → R) s,
    (A m).triple g (e.wire 0) (e.wire 1) (e.wire 2) f (e.put s) = pull (O.gate3 g) (f ∘ e.put) s

namespace Agrees
variable {A : RegisterActions Gate R d} {O : GateOps Gate R d} (h : Agrees A O)
include h

theorem gen (e : Frame d n m) (g : Gen Gate n) (f : State d m → R) (s : State d n) :
    (A m).read e.wire g f (e.put s) = pull (O.gen g) (f ∘ e.put) s := by
  induction g with
  | gate0 g =>
    rw [Actions.read, h.scalar]
    simp [GateOps.gen, pull, Matrix.one_apply, ite_mul]
  | @gate1 n g =>
    rw [Actions.read, GateOps.gen, pull_bottom]
    have r := h.single (e.comp (Frame.bottom (n:=n) (k:=1) s)) g f (split d n 1 s).1
    simp only [Frame.comp, Frame.bottom_put] at r
    exact r
  | @gate2 n g =>
    rw [Actions.read, GateOps.gen, pull_bottom]
    have r := h.pair (e.comp (Frame.bottom (n:=n) (k:=2) s)) g f (split d n 2 s).1
    simp only [Frame.comp, Frame.bottom_put] at r
    exact r
  | @gate3 n g =>
    rw [Actions.read, GateOps.gen, pull_bottom]
    have r := h.triple (e.comp (Frame.bottom (n:=n) (k:=3) s)) g f (split d n 3 s).1
    simp only [Frame.comp, Frame.bottom_put] at r
    exact r
  | @up n g ih =>
    rw [Actions.read, GateOps.gen, pull_top]
    have r := ih (e.comp (Frame.top (n:=n) (k:=1) s)) (split d n 1 s).2
    have wire : (Frame.top (n:=n) (k:=1) s).wire = Fin.succ := by
      funext i
      exact Fin.ext (Nat.add_comm 1 i.val)
    simp only [Frame.comp, Frame.top_put, wire] at r
    exact r

theorem eval (w : Circuit Gate n) (f : State d n → R) :
    (A n).eval id w f = pull (O.eval n w) f := by
  induction w using FreeMonoid.inductionOn' generalizing f with
  | one =>
    rw [Actions.eval_one, map_one]
    funext s
    exact (pull_one f s).symm
  | mul_of g w ih =>
    rw [Actions.eval_mul, Actions.eval_of, map_mul, GateOps.eval, FreeMonoid.lift_eval_of]
    change (A n).eval id w ((A n).read id g f) = _
    rw [ih]
    have eq : (A n).read id g f = pull (O.gen g) f :=
      funext (h.gen (Frame.identity d n) g f)
    rw [eq]
    exact funext fun s => (pull_mul _ _ f s).symm

theorem entry (w : Circuit Gate n) (s t : State d n) :
    (A n).eval id w (fun k => if k = t then 1 else 0) s = O.eval n w t s := by
  rw [h.eval, pull_delta]

end Agrees
end QCert.Routing
