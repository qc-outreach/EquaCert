import QCert.Delorme.Sign
import QCert.Delorme.Parity
import QCert.Delorme.Extend

/-! Simultaneous induction on the list of distinct controls. -/
noncomputable section
namespace Delorme
open scoped Real
variable {G I : Type} [Monoid G] {q : Gates I G} {a b t : I} {l : List I}

namespace Gates.Rules
variable (r : q.Rules)
include r

theorem bank (l : List I) (hl : l.Nodup) : Bank q l := by
  induction l with
  | nil => exact r.start
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp hl
    have d := ih hl
    have fresh {i : I} (hi : i ∉ b :: l) : i ≠ b ∧ i ∉ l := not_or.mp (mt List.mem_cons.mpr hi)
    exact {
      good := fun ht => r.nextGood d hl hb (fresh ht).2 (fresh ht).1.symm
      basis := fun ht => r.nextBasis hl hb (fresh ht).2 (fresh ht).1.symm
      rest := fun ht => r.nextRest d hl hb (fresh ht).2 (fresh ht).1.symm
      diag := fun ht => r.nextDiag d hl hb (fresh ht).2 (fresh ht).1.symm
      guards := fun ha ht => r.nextGuards r.links d hl hb ha ht
      axis := fun ha ht => r.nextAxis r.links d hl hb ha ht
      plain := fun ha ht => r.nextPlain r.links d hl hb ha ht
      par := fun ha ht => r.nextPar r.links d hl hb ha ht
      raw := fun ha ht => r.nextRaw r.links d hl hb ha ht
      old := fun ha ht => r.nextOld r.links d hl hb ha ht }

theorem complete (l : List I) (t : I) (hl : l.Nodup) (ht : t ∉ l) :
    Faithful (q.ctrl l t) := (r.bank l hl).good ht

end Gates.Rules
end Delorme
