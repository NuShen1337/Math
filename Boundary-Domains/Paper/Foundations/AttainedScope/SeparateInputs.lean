import Paper.Foundations.HomInput.StandardAttainment

/-! # Which inputs are needed for each part of the attained threshold problem -/

noncomputable section
namespace BoundaryDomains.Attained

open Finset Filter Topology
open scoped Classical ComplexOrder

open Effective Flips

theorem integer_test (h : RealInput.Ordinary) :
    Computes Zero (fun x : (Board × ℕ) × ℕ => integerReaches x.1 x.2) := by
  have ht : Run Zero (fun x : (Board × ℕ) × ℕ => (truncate x.1,x.2)) :=
    (truncate_run.comp Run.fst).pair Run.snd
  exact ((test_reaches h).comp ht).ext (fun x => truncate_at_order x.1 x.2)

theorem integer_enumeration (h : RealInput.Ordinary) :
    Lists Zero integerAttained := by
  exact ⟨_,integer_test h,fun _ => Iff.rfl⟩

theorem integer_hardness (h : HomInput.OrdinaryOdd) :
    ∀ p : ℕ → Prop, Lists Zero p → ManyOne p integerAttained := by
  intro p hp
  obtain ⟨g,hg,he⟩ := HomInput.odd_input h p hp
  obtain ⟨F,hF,_,_,hr⟩ := short_hom oddThree
  exact ⟨_,hF.comp hg,fun i => (he i).trans (hr _)⟩

theorem integer_undecidable (h : HomInput.OrdinaryCycle) :
    ¬Computes Zero integerAttained := by
  obtain ⟨f,hf,_,hn⟩ := integer_cycle_family (HomInput.cycle_input h)
  exact fun hd => hn (hd.comp hf)

theorem order_obstruction (dec : RealInput.Ordinary) (h : HomInput.OrdinaryCycle) :
    ¬∃ f : Board × ℕ → ℕ, Run Zero f ∧
      ∀ a, integerAttained a → ∃ d ≤ f a, integerReaches a d := by
  rintro ⟨f,hf,hb⟩
  apply integer_undecidable h
  exact ((integer_test dec).ex_le hf).ext fun a =>
    ⟨fun ⟨d,_,hd⟩ => ⟨d,hd⟩,hb a⟩

end BoundaryDomains.Attained
