import Theoretical.Inverse.PrintedWords.OrdinaryDate
import Theoretical.Foundations.Oracle.OracleLoop
import Theoretical.Inverse.Timetable.TimesBasic

import Theoretical.Foundations.Oracle.OracleSearch

/-! # Unbounded search for the next completed row -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open Effective
variable {g : ℕ → Mark} {T : ℕ → ℕ}

theorem find_marker (h : Printed g T)
    (hg : Run Zero (fun i => if (g i).endRow then 1 else (0:ℕ))) :
    ∃ d : ℕ → ℕ, Run Zero d ∧ ∀ i, d (start T i)=duration T i := by
  let R (z : ℕ × ℕ) := (g (z.1+z.2)).endRow=true ∧
    ∀ j < z.2, (g (z.1+j)).endRow=false
  have hr : Computes Zero R := by
    have hb : Computes Zero (fun z : (ℕ × ℕ) × ℕ => (g (z.1.1+z.2)).endRow=false) := by
      refine ((hg.comp ((Run.fst.left).nadd Run.snd)).neqNat (.const 0)).ext ?_
      intro z
      simp
    have ha : Computes Zero (fun z : ℕ × ℕ => (g (z.1+z.2)).endRow=true) := by
      refine ((hg.comp (Run.fst.nadd Run.snd)).neqNat (.const 1)).ext ?_
      intro z
      simp
    exact ha.and (hb.all_lt Run.snd)
  have hex (a : ℕ) : ∃ b, R (a,b) := by
    have he : ∃ b, (g (a+b)).endRow=true :=
      ⟨T a-a,by rw [Nat.add_sub_of_le (show a ≤ T a from h.inc.id_le a),h.last]⟩
    refine ⟨Nat.find he,Nat.find_spec he,fun j hj => ?_⟩
    exact Bool.eq_false_iff.mpr (Nat.find_min he hj)
  obtain ⟨d,hd,he⟩ := hr.select hex
  refine ⟨d,hd,fun i => ?_⟩
  have ⟨hl,hu⟩ := he (start T i)
  rcases lt_trichotomy (d (start T i)) (duration T i) with hj|hj|hj
  · exact (Bool.noConfusion (hl.symm.trans (h.before i _ hj)))
  · exact hj
  · have hh : (g (start T i+duration T i)).endRow=false := hu _ hj
    rw [at_end h.inc,h.last] at hh
    cases hh

end BoundaryDomains.Counter
