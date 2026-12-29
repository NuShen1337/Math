import Theoretical.Foundations.Safe.CapRead
import Paper.Foundations.Resources.Queries

/-! # Strict lower cuts for the all-order envelope -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

theorem window_lower (h : Computes Zero query) :
    Lists Zero (fun p : WindowInput => 0 ≤ p.2.1 ∧ (p.2.2 : ℝ) < p.1.B p.2.1) := by
  have hv : Run Zero (fun z : WindowInput × ℕ => value (z.1.1,z.2,z.1.2.1)) :=
    Run.fst.left.finite_value Run.snd Run.fst.right.left h
  have hz0 : Run Zero (fun z : WindowInput × ℕ => z.1.2.1) := Run.fst.right.left
  have ht := ((Run.const 0).qle hz0).and
    (((Run.const 0).nlt Run.snd).and (Run.fst.right.right.qlt hv))
  refine ⟨_,ht,fun p => ?_⟩
  constructor
  · rintro ⟨hz,hs⟩
    obtain ⟨d,hd,he⟩ := (envelope_gt_iff (Rat.cast_nonneg.mpr hz)).mp hs
    refine ⟨d,hz,hd,?_⟩
    rw [← Rat.cast_lt (K:=ℝ),value_eq _ hd hz]
    exact he
  · rintro ⟨d,hz,hd,he⟩
    refine ⟨hz,(envelope_gt_iff (Rat.cast_nonneg.mpr hz)).mpr ⟨d,hd,?_⟩⟩
    exact (Rat.cast_lt.mpr he).trans_eq (value_eq _ hd hz)

theorem lower_at {T : A → Graph} {z r : A → ℚ} (q : Computes Zero query)
    (ht : Run X T) (hz : Run X z) (hr : Run X r) (hp : ∀ a, 0 ≤ z a) :
    Lists X (fun a => (r a : ℝ) < (T a).B (z a)) := by
  exact ((window_lower q).lift.comp (ht.pair (hz.pair hr))).ext
    (fun a => and_iff_right (hp a))

theorem strict_lower (q : Computes Zero query) :
    Lists Zero (fun p : Graph × ℚ => (p.2 : ℝ) < p.1.A) := by
  exact (lower_at q Run.fst (.const 0) Run.snd (fun _ => le_rfl)).ext
    (fun _ => by simp only [Rat.cast_zero]; exact Iff.rfl)

end BoundaryDomains.Effective
