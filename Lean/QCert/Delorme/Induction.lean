import QCert.Control.Induction
import QCert.Delorme.Sign
import QCert.Delorme.Parity
import QCert.Delorme.Extend

/-! Simultaneous induction on the list of distinct controls. -/
noncomputable section
namespace Delorme
open QCert.Control
variable {G I : Type} [Monoid G] {q : Gates I G}

namespace Gates.Rules
variable (r : q.Rules)
include r

/-- Extend the four one-target laws and the six two-target laws together. -/
theorem bankInvariant : Invariant (Bank q) where
  start := r.start
  step := by
    intro l b d hl hb
    exact {
      good := fun ht => freshTarget ht (fun h ne => r.nextGood d hl hb h ne)
      basis := fun ht => freshTarget ht (r.nextBasis hl hb)
      rest := fun ht => freshTarget ht (r.nextRest d hl hb)
      diag := fun ht => freshTarget ht (r.nextDiag d hl hb)
      guards := fun ha ht => r.nextGuards r.links d hl hb ha ht
      axis := fun ha ht => r.nextAxis r.links d hl hb ha ht
      plain := fun ha ht => r.nextPlain r.links d hl hb ha ht
      par := fun ha ht => r.nextPar r.links d hl hb ha ht
      raw := fun ha ht => r.nextRaw r.links d hl hb ha ht
      old := fun ha ht => r.nextOld hl hb ha ht }

theorem bank (l : List I) (hl : l.Nodup) : Bank q l :=
  r.bankInvariant.holds l hl

theorem complete (l : List I) (t : I) (hl : l.Nodup) (ht : t ∉ l) :
    Faithful (q.ctrl l t) :=
  r.bankInvariant.complete (fun l t => Faithful (q.ctrl l t))
    (fun d ht => d.good ht) l t hl ht

end Gates.Rules
end Delorme
