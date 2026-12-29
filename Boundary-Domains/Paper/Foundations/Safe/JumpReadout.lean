import Paper.Foundations.EffectiveCuts.NumericSource
import Paper.Foundations.Safe.MeasureEnvelope

/-! # Any uniform reading between the two endpoints computes the jump -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem measures_jump (h : MIPHalting) {u : Graph → ℝ} (hm : Measures X u)
    (hl : ∀ T, T.A ≤ u T) (hr : ∀ T, u T ≤ T.a) : Run X jump := by
  obtain ⟨F,hF,he⟩ := h.numeric
  have ha := hm.comp hF.graph.lift
  have hb : Measures X (fun e => (F.m e:ℝ) - 1/4) := by
    apply (hF.count.toRat.lift.measure.sub (Measures.const (1/4:ℚ))).ext
    intro e
    push_cast
    rfl
  have hy (e : ℕ) (hh : Halt e) : (F.m e:ℝ) - 1/4 < u (F.table e) := by
    have hi := hl (F.table e)
    rw [((he e).2.2.1 hh).1] at hi
    linarith
  have hn (e : ℕ) (hh : ¬Halt e) : u (F.table e) < (F.m e:ℝ) - 1/4 := by
    linarith [(he e).2.2.2 hh,hr (F.table e)]
  have ht : Lists X Halt := (hb.lt ha).ext (fun e =>
    ⟨fun he => Classical.byContradiction fun hh => (hn e hh).not_ge he.le,hy e⟩)
  have hf : Lists X (fun e => ¬Halt e) := (ha.lt hb).ext (fun e =>
    ⟨fun he hh => (hy e hh).not_ge he.le,hn e⟩)
  exact ht.decide hf

theorem strict_iff_jump (h : MIPHalting) (q : Computes Zero query) :
    Measures X Graph.A ↔ Run X jump := by
  exact ⟨fun hm => measures_jump h hm (fun _ => le_rfl) Graph.le_soft,measure_strict q⟩

theorem Measures.soft_jump (h : MIPHalting) (hm : Measures X Graph.a) : Run X jump := by
  exact measures_jump h hm Graph.le_soft (fun _ => le_rfl)

end BoundaryDomains.Effective
