import Theoretical.Foundations.FiniteTestPatterns.WordRegister

/-! # Variable identification by a bounded search through the one-hot columns -/

noncomputable section
namespace BoundaryDomains.Bounded

open Matrix Program Compiler Short Template Effective
open FiniteTest hiding Test
open scoped Classical

variable {A W I : Type} {S : Frame A} {x y z : A → ℕ}

variable [Fintype W] [Fintype I] (p : BoundedList I W)

theorem BoundedList.identify (i j : ℕ) (w z : W) :
    (∃ v < p.vars, p.tape[p.address i (p.port w v)]? = some true ∧
      p.tape[p.address j (p.port z v)]? = some true) ↔
      p.wire (p.atRow i) w = p.wire (p.atRow j) z := by
  constructor
  · rintro ⟨v,hv,h₁,h₂⟩
    exact Fin.ext (((p.at_wire i w hv).mp h₁).trans ((p.at_wire j z hv).mp h₂).symm)
  · intro h
    have hv := (p.wire (p.atRow j) z).isLt
    exact ⟨_,hv,(p.at_wire i w hv).mpr (congrArg Fin.val h),(p.at_wire j z hv).mpr rfl⟩

theorem list_legible : Legible (listInput I W) := by
  refine ⟨count_known.ext (fun p => (Fintype.card_fin p.count).symm),fun w z => ?_⟩
  let T := base (listInput I W).word
  have hf : Pull T (extend (extend T)) (fun x => x.1.1) := Pull.up.comp Pull.up
  have he := reads_wire (hf.comp Pull.up) Quick.index.up.up Quick.index w
  have hj := reads_wire (hf.comp Pull.up) Quick.index.up Quick.index z
  apply ((vars_known.comp hf).ex_lt (he.and hj)).ext
  intro a
  rw [read_at,read_at]
  exact a.1.1.identify a.1.2 a.2 w z

end BoundaryDomains.Bounded
