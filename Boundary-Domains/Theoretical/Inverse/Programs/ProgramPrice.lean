import Theoretical.Inverse.Programs.ProgramEval

/-! # Minimum cost in one dimension and the infimum over positive orders -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

variable {V J : Type*} {d : ℕ} {F : Coeff} {L : J → Expr V}
  {t s : ℝ} {X : Table V d}
variable [Fintype J]

theorem price_attained (F : Coeff) (L : J → Expr V) (d : ℕ) (t : ℝ) :
    ∃ X : Table V d, Feasible F X ∧ (numerator L t X : ℝ)/d = price F L d t := by
  have h : (charges F L d t).Nonempty := ⟨_,_,feasible_identity F d,rfl⟩
  obtain ⟨X,hx,he⟩ := Nat.sInf_mem h
  exact ⟨X,hx,by rw [he]; rfl⟩

theorem price_le (L : J → Expr V) (t : ℝ) (hx : Feasible F X) :
    price F L d t ≤ (numerator L t X : ℝ)/d := by
  have h : numerator L t X ∈ charges F L d t := ⟨X,hx,rfl⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sInf_le h)) (by positivity)

theorem price_nonneg (F : Coeff) (L : J → Expr V) (d : ℕ) (t : ℝ) :
    0 ≤ price F L d t := by
  unfold price
  positivity

theorem price_antitone (F : Coeff) (L : J → Expr V) (d : ℕ) (hs : 0 ≤ s) (ht : s ≤ t) :
    price F L d t ≤ price F L d s := by
  obtain ⟨X,hx,he⟩ := price_attained F L d s
  rw [← he]
  exact (price_le L t hx).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Finset.sum_le_sum fun _ _ => badCount_mono _ hs ht)) (by positivity))

theorem best_le (F : Coeff) (L : J → Expr V) (t : ℝ) (hd : 0 < d) :
    best F L t ≤ price F L d t := by
  apply csInf_le _ (show price F L d t ∈ {x | ∃ k, 0 < k ∧ price F L k t = x}
    from ⟨d,hd,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨k,_,rfl⟩
  exact price_nonneg _ _ _ _

theorem le_best {a : ℝ} (h : ∀ d, 0 < d → a ≤ price F L d t) : a ≤ best F L t := by
  refine le_csInf ⟨_,1,one_pos,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  exact h d hd

theorem best_nonneg (F : Coeff) (L : J → Expr V) (t : ℝ) : 0 ≤ best F L t := by
  exact le_best fun _ _ => price_nonneg _ _ _ _

theorem best_antitone (F : Coeff) (L : J → Expr V) (hs : 0 ≤ s) (ht : s ≤ t) :
    best F L t ≤ best F L s := by
  exact le_best fun d hd => (best_le F L t hd).trans (price_antitone F L d hs ht)

theorem best_le_limiting (F : Coeff) (L : J → Expr V) (ht : 0 < t) :
    best F L t ≤ limiting F L := by
  apply le_csSup _ (show best F L t ∈ {x | ∃ u, 0 < u ∧ best F L u = x} from ⟨t,ht,rfl⟩)
  refine ⟨best F L 0,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact best_antitone _ _ le_rfl hu.le

theorem limiting_le {a : ℝ} (h : ∀ t, 0 < t → best F L t ≤ a) :
    limiting F L ≤ a := by
  refine csSup_le ⟨_,1,one_pos,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht

theorem varying_limit (F : Coeff) (L : J → Expr V) :
    Tendsto (best F L) (𝓝[>] 0) (𝓝 (limiting F L)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := exists_lt_of_lt_csSup
      (show {x | ∃ u, 0 < u ∧ best F L u = x}.Nonempty from ⟨_,1,one_pos,rfl⟩) ha
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw)] with t ht h
    exact he.trans_le (best_antitone _ _ (le_of_lt ht) (le_of_lt h))
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (best_le_limiting F L ht).trans_lt ha

end BoundaryDomains.Program
