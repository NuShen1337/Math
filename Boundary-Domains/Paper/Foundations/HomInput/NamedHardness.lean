import Theoretical.Foundations.HomInput.NameCases
import Theoretical.Foundations.SourcePrograms.ProgramSpecialization
import Theoretical.Foundations.HomInput.DecodeRelation
import Theoretical.Foundations.HomInput.InputPrograms
import Statement.Foundations.Attained.OddHypotheses

/-! # Transporting both external results to numbered simple graphs -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

open Attained

theorem odd_input (h : OrdinaryOdd) : OddHardness := by
  intro p hp
  obtain ⟨r,hr,he⟩ := domain_of_list hp
  obtain ⟨b,hb,hb'⟩ := specialize_blank hr
  obtain ⟨f,hf,hf'⟩ := h
  exact ⟨_,(read_code oddThree.n).comp (.of_computable (hf.comp hb)),
    fun n => (he n).trans ((hb' n).symm.trans ((hf' (b n)).trans (named_odd _)))⟩

theorem cycle_input (h : OrdinaryCycle) : CycleUndecidable := by
  intro hc
  apply h
  apply zero_decider
  exact (hc.comp (read_code fiveCycle.n)).ext (fun n => (named_cycle n).symm)

end BoundaryDomains.HomInput
