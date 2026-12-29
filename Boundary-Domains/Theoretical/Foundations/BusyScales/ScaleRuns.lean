import Statement.Foundations.BusyScales.BusyScales
import Theoretical.Foundations.Oracle.OracleLoop

/-! # Computing both size changes by bounded search -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

variable {u : ℕ → ℕ}

theorem padding_run (hu : Run Zero u) : Run Zero (paddingScale u) := by
  exact Run.id.succ.nadd ((hu.comp Run.snd).sup ((Run.const 2).npow Run.id))

theorem inverse_run (hu : Run Zero u) : Run Zero (inverseScale u) := by
  exact ((((padding_run hu).comp Run.snd).nle Run.fst).ite
    Run.snd (Run.const 0)).sup Run.id

theorem size_scan {f : ℕ → ℕ} (hf : Run Zero f) (hu : Run Zero u) :
    Run Zero (fun k => (Finset.range (paddingScale u (k+1))).sup f) := by
  exact (hf.comp Run.snd).sup ((padding_run hu).comp Run.id.succ)

end BoundaryDomains.Effective
