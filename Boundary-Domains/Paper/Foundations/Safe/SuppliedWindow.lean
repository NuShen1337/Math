import Paper.Foundations.Safe.OrderSolver
import Paper.Foundations.Safe.WindowSelection

/-! # The exact oracle degree of a cap at a supplied window -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {F : Samples}

theorem SuppliesCaps.unit (h : SuppliesCaps X) : UnitCaps X := by
  obtain ⟨D,hD,he⟩ := h
  refine ⟨_,hD.comp (Run.id.pair
    ((standard_run.lift.comp Run.id.order).pair (.const 1))),fun T _ => ?_⟩
  simpa only [Rat.cast_one,id_eq] using! he T (standardWindow T.n) 1 (standard_pos _) zero_lt_one

theorem UnitCaps.soft (h : UnitCaps X) : SoftCaps X := by
  obtain ⟨D,hD,he⟩ := h
  refine ⟨_,hD,fun T ht => ?_⟩
  obtain ⟨hd,hs⟩ := he T ht
  have hle : T.a ≤ T.B (standardWindow T.n) :=
    soft_le_envelope _ _ (Rat.cast_pos.mpr (standard_pos _))
  exact ⟨hd,(sub_le_sub hle le_rfl).trans hs⟩

theorem Separated.soft_solver (h : Separated F) (q : Computes Zero query)
    (hd : SoftCaps X) : Run X jump := by
  obtain ⟨D,hD,he⟩ := hd
  have ht := h.graph.lift.copies (Run.const (X:=X) 4)
  have hw := standard_run.lift.comp ht.order
  have hv := ht.finite_cap (hD.comp ht) hw q
  have hm : Run X (fun e => (4:ℚ)*F.m e - 3/2) :=
    ((Run.const 4).qmul h.count.lift.toRat).qsub (Run.const (3/2:ℚ))
  have hdec : Computes X Halt := by
    refine (hm.qle hv).ext (fun e => ?_)
    obtain ⟨h1,h2⟩ := he _ (h.four_order e)
    exact (h.four_test h1 h2).symm
  exact hdec

theorem supplied_window (h : Separated F) (q : Computes Zero query) :
    SuppliesCaps jump ∧
    (∀ Y : Oracle, SuppliesCaps Y ↔ Run Y jump) ∧
    (∀ Y : Oracle, UnitCaps Y ↔ Run Y jump) ∧
    ∀ Y : Oracle, SoftCaps Y ↔ Run Y jump := by
  exact ⟨supplied_upper q Run.oracle,
    fun _ => ⟨fun hc => h.soft_solver q hc.unit.soft,supplied_upper q⟩,
    fun _ => ⟨fun hc => h.soft_solver q hc.soft,fun hY => (supplied_upper q hY).unit⟩,
    fun _ => ⟨h.soft_solver q,fun hY => (supplied_upper q hY).unit.soft⟩⟩

end BoundaryDomains.Effective
