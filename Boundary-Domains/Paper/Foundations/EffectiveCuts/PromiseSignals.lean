import Paper.Foundations.EffectiveCuts.PromiseImages
import Paper.Foundations.EffectiveCuts.UnitValues
import Statement.Foundations.EffectiveCuts.SeparatorData
import Theoretical.Foundations.Oracle.Halting

/-! # Non-enumerability in both directions of the promised gap test -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Separates.inseparable {p : Graph → Prop} (hp : Separates p) (h : MIPHalting) :
    ¬ Lists Zero p ∧ ¬ Lists Zero (fun T => ¬p T) := by
  obtain ⟨U⟩ := unit_graph_exists
  obtain ⟨Y,Z,hy,hz,he⟩ := U.opposites h
  constructor
  · intro hl
    apply no_complement
    apply (hl.comp hz).ext
    intro e
    obtain ⟨_,hc,ht,hf⟩ := he e
    exact ⟨fun hv hh => (hp _ hc).2 (ht hh).2 hv,fun hh => (hp _ hc).1 (hf hh).2⟩
  · intro hl
    apply no_complement
    apply (hl.comp hy).ext
    intro e
    obtain ⟨hc,_,ht,hf⟩ := he e
    exact ⟨fun hv hh => hv ((hp _ hc).1 (ht hh).1),fun hh => (hp _ hc).2 (hf hh).1⟩

theorem HalfAccuracy.separates {f : Graph → ℚ} (hf : HalfAccuracy f) :
    Separates (fun T => 1/2 < f T) := by
  intro T hc
  constructor
  · intro ht
    have hh := (abs_lt.mp (hf T hc (Or.inr ht))).1
    rw [ht] at hh
    apply Rat.cast_lt (K := ℝ) |>.mp
    push_cast
    linarith
  · intro ht
    have hh := (abs_lt.mp (hf T hc (Or.inl ht))).2
    rw [ht,sub_zero] at hh
    apply not_lt.mpr
    apply le_of_lt
    apply Rat.cast_lt (K := ℝ) |>.mp
    push_cast
    exact hh

theorem no_half (h : MIPHalting) :
    (¬∃ f : Graph → ℚ, Run Zero f ∧ HalfAccuracy f) ∧
    ∀ p : Graph → Prop, Separates p → ¬ Lists Zero p ∧ ¬ Lists Zero (fun T => ¬p T) := by
  refine ⟨?_,fun _ hp => hp.inseparable h⟩
  rintro ⟨f,hf,ha⟩
  exact (ha.separates.inseparable h).1 (((Run.const (1/2:ℚ)).qlt hf).lists)

end BoundaryDomains.Effective
