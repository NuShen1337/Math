import Statement.Foundations.EffectiveCuts.LabelledCut
import Theoretical.Foundations.Oracle.OracleSearch
import Theoretical.Foundations.GameCoding.PartitionEnumeration
import Theoretical.Foundations.GameCoding.PartitionBound

/-! # Recognizing and printing clique certificates -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open Saturation

theorem check_colouring : Computes Zero Colouring := by
  exact (Run.snd.right.nlt (Run.snd.left.npow Run.fst.order)).and
    (checks_assignment Run.fst Run.snd.left Run.snd.right)

theorem Colouring.partition {w : Coloured} (hc : Colouring w) :
    HasPartition w.1.G w.2.1 := by
  exact (colour_search _ _).mp ⟨w.2.2,hc.1,hc.2⟩

theorem Colouring.cap {w : Coloured} (hc : Colouring w) : w.1.a ≤ w.2.1 := by
  exact hc.partition.soft_le .complex

theorem supply_colouring {G : A → Graph} {m : A → ℕ}
    (hG : Run X G) (hm : Run X m) (h : ∀ a, HasPartition (G a).G (m a)) :
    ∃ c : A → ℕ, Run X c ∧ ∀ a, Colouring (G a,m a,c a) := by
  have hd : Computes X (fun z : A × ℕ => Colouring (G z.1,m z.1,z.2)) :=
    check_colouring.lift.comp ((hG.comp Run.fst).pair ((hm.comp Run.fst).pair Run.snd))
  exact hd.select (fun a => (colour_search _ _).mpr (h a))

end BoundaryDomains.Effective
