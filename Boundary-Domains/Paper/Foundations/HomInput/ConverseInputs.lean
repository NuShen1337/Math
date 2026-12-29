import Paper.Foundations.HomInput.NamedHardness
import Theoretical.Foundations.HomInput.GraphNames
import Theoretical.Foundations.Oracle.PiLogic

/-! # Equivalence of the ordinary and internally numbered source problems -/

noncomputable section
namespace BoundaryDomains.HomInput

open Effective Flips Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V W U : Type} {d n k : ℕ} {Y : Graph}

open Nat.Partrec Encodable Attained

theorem list_of_domain {r : ℕ →. ℕ} (hr : Partrec r) :
    Lists Zero (fun i => (r i).Dom) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hr)
  have h : Primrec (fun i : ℕ => encode (Code.evaln i.unpair.2 c i.unpair.1)) :=
    Primrec.encode.comp (Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.unpair).pair (Primrec.const c)).pair
        (Primrec.fst.comp Primrec.unpair)))
  have hm : Run Zero (fun u : ℕ × ℕ => encode (Code.evaln u.2 c u.1)) := by
    apply ((Run.of_computable h.to_comp).comp (Run.fst.npair Run.snd)).ext
    intro u
    simp
  have he : Computes Zero (fun u : ℕ × ℕ => (Code.evaln u.2 c u.1).isSome = true) := by
    apply ((Run.const 0).nlt hm).ext
    intro u
    cases Code.evaln u.2 c u.1 <;> simp
  refine ⟨_,he,fun i => ?_⟩
  change (r i).Dom ↔ ∃ t, (Code.evaln t c i).isSome = true
  rw [Part.dom_iff_mem,← hc]
  simp only [Code.evaln_complete,Option.isSome_iff_exists]
  exact exists_comm

theorem odd_equivalent : OrdinaryOdd ↔ OddHardness := by
  refine ⟨odd_input,fun h => ?_⟩
  obtain ⟨f,hf,he⟩ := (h _ (list_of_domain programHalts_enumerable)).trans graph_languages.1
  exact ⟨f,hf.computable,he⟩

theorem cycle_equivalent : OrdinaryCycle ↔ CycleUndecidable := by
  refine ⟨cycle_input,fun h => ?_⟩
  rintro ⟨f,hf,he⟩
  obtain ⟨g,hg,he'⟩ := graph_languages.2.2.1
  have hc : Computes Zero cycleInput :=
    ((Run.of_computable hf).neqNat (Run.const 0)).ext he
  exact h ((hc.comp hg).ext (fun a => (he' a).symm))

end BoundaryDomains.HomInput
