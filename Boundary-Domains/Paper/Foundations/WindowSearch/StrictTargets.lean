import Theoretical.Foundations.WindowSearch.SelectionCode
import Paper.Foundations.Safe.WindowLower
import Paper.Foundations.RealInput.RealOrder

/-! # Finite attainment and returning a physical order below the envelope -/

noncomputable section
namespace BoundaryDomains.Effective

open FiniteTest
open scoped Classical

theorem attained_cut (h : RealInput.Ordinary) :
    Lists Zero (fun p : Graph × ℚ =>
      ∃ d, 0 < d ∧ (p.2:ℝ) ≤ p.1.S d 0) ∧
    ∀ (T : Graph) (t : ℚ),
      (∃ d, 0 < d ∧ (t:ℝ) ≤ T.S d 0) ↔
      (t:ℝ) < T.A ∨ (t:ℝ) = T.A ∧ ∃ d, 0 < d ∧ T.S d 0 = T.A := by
  constructor
  · have ht : Computes Zero (fun z : (Graph × ℚ) × ℕ =>
        query (z.1.1,z.2,0,z.1.2)) :=
      (RealInput.finite_order h).comp (Run.fst.left.pair
        (Run.snd.pair ((Run.const 0).pair Run.fst.right)))
    exact ht.lists.exists_code.ext (fun p => by simp [query])
  intro T t
  constructor
  · rintro ⟨d,hd,hv⟩
    have hu : T.S d 0 ≤ T.A := optimum_le_envelope _ _ hd le_rfl
    rcases (hv.trans hu).lt_or_eq with hl|he
    · exact Or.inl hl
    exact Or.inr ⟨he,d,hd,hu.antisymm (he.ge.trans hv)⟩
  · rintro (hl|⟨he,d,hd,hv⟩)
    · obtain ⟨d,hd,hv⟩ := (envelope_gt_iff le_rfl).mp hl
      exact ⟨d,hd,hv.le⟩
    exact ⟨d,hd,he.le.trans hv.ge⟩

theorem margin_order (h : RealInput.Ordinary) :
    ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ i (T : Graph) (z t : ℚ), read i = (T,z,t) → 0 ≤ z →
      ((f i).Dom ↔ (t:ℝ) < T.B z) ∧ ∀ d ∈ f i, 0 < d ∧ (t:ℝ) < T.S d z := by
  have hv : Run Zero (fun x : WindowInput × ℕ => value (x.1.1,x.2,x.1.2.1)) :=
    Run.fst.left.finite_value Run.snd Run.fst.right.left (RealInput.finite_order h)
  have ht := ((Run.const 0).nlt Run.snd).and (Run.fst.right.right.qlt hv)
  obtain ⟨f,hf,hr⟩ := ht.partial_select
  refine ⟨f,hf,?_⟩
  intro i T z t hi hz
  have hp := hr i
  rw [hi] at hp
  have conv (d : ℕ) (hd : 0 < d) : t < value (T,d,z) ↔ (t:ℝ) < T.S d z := by
    rw [← Rat.cast_lt (K:=ℝ),value_eq T hd hz]
  refine ⟨hp.1.trans (Iff.trans ?_ (envelope_gt_iff (Rat.cast_nonneg.mpr hz)).symm),?_⟩
  · exact exists_congr (fun d => and_congr_right (conv d))
  intro d hd
  exact ⟨(hp.2 d hd).1,(conv d (hp.2 d hd).1).mp (hp.2 d hd).2⟩

end BoundaryDomains.Effective
