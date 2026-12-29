import Theoretical.Foundations.RankObstruction.MetricWord

/-! # Pulling the good subspaces back through all preceding letters -/

noncomputable section
namespace BoundaryDomains.Forms

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix RankCost
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {ι : Type*}
open Module

theorem word_pullback (U V : ι → Sq d) (w : List ι) :
    ∃ L : Submodule ℂ (Fin d → ℂ),
      d ≤ finrank ℂ L + (w.map fun i => (U i - V i).rank).sum ∧
      ∀ p s, p ++ s = w → ∀ x ∈ L,
        (s.map U).prod *ᵥ x = (s.map V).prod *ᵥ x := by
  induction w with
  | nil =>
    refine ⟨⊤, by simp, ?_⟩
    intro p s h x _
    rw [(List.append_eq_nil_iff.mp h).2]
    rfl
  | cons i w ih =>
    obtain ⟨L,hl,he⟩ := ih
    let A := (U i - V i) * (w.map U).prod
    let K := A.mulVecLin.ker
    refine ⟨L ⊓ K,?_,?_⟩
    · have hk : A.rank + finrank ℂ K = finrank ℂ (Fin d → ℂ) :=
        A.mulVecLin.finrank_range_add_finrank_ker
      have hcap := (L ⊔ K).finrank_le
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq L K
      have hA : A.rank ≤ (U i - V i).rank := rank_mul_le_left _ _
      simp only [List.map_cons,List.sum_cons]
      omega
    · intro p s hs x hx
      cases p with
      | nil =>
        have hs' : s = i::w := hs
        have hA := LinearMap.mem_ker.mp hx.2
        change ((U i - V i) * (w.map U).prod) *ᵥ x = 0 at hA
        rw [← mulVec_mulVec,sub_mulVec,sub_eq_zero] at hA
        rw [hs',List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
          ← mulVec_mulVec,← mulVec_mulVec,hA,he [] w rfl x hx.1]
      | cons j p =>
        exact he p s (List.cons.inj hs).2 x hx.1

theorem word_on_subspace [NeZero d] (U V : ι → Sq d) (w : List ι) {b c : ℝ}
    (hb : 0 ≤ b) (hr : ∀ i ∈ w, ((U i - V i).rank : ℝ) ≤ c)
    (hn : ∀ i ∈ w, ‖V i‖ ≤ b) :
    ∃ L : Submodule ℂ (Fin d → ℂ), (d:ℝ) ≤ finrank ℂ L + w.length*c ∧
      ∀ p s, p ++ s = w → ∀ x ∈ L,
        ‖WithLp.toLp 2 ((s.map U).prod *ᵥ x)‖ ≤ b^s.length * ‖WithLp.toLp 2 x‖ := by
  obtain ⟨L,hL,h⟩ := word_pullback U V w
  refine ⟨L,?_,?_⟩
  · refine (Nat.cast_le.mpr hL).trans ?_
    rw [Nat.cast_add]
    exact add_le_add le_rfl (sum_rank U V w hr)
  intro p s hs x hx
  rw [h p s hs x hx]
  have he := product_norm V s hb (fun i hi => hn i (by rw [← hs]; exact List.mem_append_right _ hi))
  exact (l2_opNorm_mulVec _ (WithLp.toLp 2 x)).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem exponential_budget {n : ℕ} (hn : 1 ≤ n) :
    ((16*(n:ℝ)+1)/(16*n-1))^n ≤ Real.exp (1/4) ∧ Real.exp (1/4) < 3/2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 16*(n:ℝ)-1 := by linarith
  have hq : 0 < (16*(n:ℝ)+1)/(16*n-1) := by positivity
  constructor
  · rw [← Real.log_le_iff_le_exp (pow_pos hq n),Real.log_pow]
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) (Nat.cast_nonneg n)).trans ?_
    rw [div_sub_one hp.ne',← mul_div_assoc,div_le_iff₀ hp]
    linarith
  · have h := Real.add_one_le_exp (-(1/4:ℝ))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
    linarith

end BoundaryDomains.Forms
