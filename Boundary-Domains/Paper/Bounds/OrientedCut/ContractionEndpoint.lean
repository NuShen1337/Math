import Paper.Bounds.OrientedCut.ContractionTest
import Paper.Foundations.Resources.Limits

/-! # Independence of the two endpoints from the orientation -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset Spectral
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {R : V → Finset V}
  {d Δ : ℕ} {H A B : Square d} {P D : Table V d} {z w : ℝ}

open Filter Topology
variable [Fintype V]

theorem value_ceiling (hc : ∀ i j, E i j → i ∈ R j ∨ j ∈ R i)
    (hz : 0 ≤ z) (hd : 0 < d) :
    value R d z ≤ envelope .complex E (2*Real.sqrt z) := by
  obtain ⟨P,hp,hu⟩ := optimum_attained .complex E d (show 0 ≤ 2*Real.sqrt z by positivity)
  exact (value_upper hc hz d).trans (hu.symm.le.trans (hp.le_envelope hd))

theorem all_upper (hc : ∀ i j, E i j → i ∈ R j ∨ j ∈ R i) (hz : 0 ≤ z) :
    allOrders R z ≤ envelope .complex E (2*Real.sqrt z) := by
  refine csSup_le ⟨_,1,Nat.one_pos,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  exact value_ceiling hc hz hd

theorem all_lower (he : ∀ i j, i ∈ R j → E i j ∨ E j i)
    (hc : ∀ i j, E i j → i ∈ R j ∨ j ∈ R i) (hΔ : ∀ i, (R i).card ≤ Δ)
    (hw : 0 ≤ w) (ht : (Δ:ℝ)*w^2 ≤ z) :
    envelope .complex E w ≤ allOrders R z := by
  have hz : 0 ≤ z := (by positivity : 0 ≤ (Δ:ℝ)*w^2).trans ht
  refine envelope_le hw fun d hd P hp =>
    hp.le_optimum.trans ((value_lower he hc hΔ hw ht d).trans ?_)
  refine le_csSup ⟨envelope .complex E (2*Real.sqrt z),?_⟩ ⟨d,hd,rfl⟩
  rintro _ ⟨n,hn,rfl⟩
  exact value_ceiling hc hz hn

theorem all_soft (he : ∀ i j, i ∈ R j → E i j ∨ E j i)
    (hc : ∀ i j, E i j → i ∈ R j ∨ j ∈ R i) (hΔ : ∀ i, (R i).card ≤ Δ)
    (hz : 0 < z) : soft .complex E ≤ allOrders R z := by
  have hp : 0 < (Δ:ℝ) + 1 := by positivity
  have hw := Real.sqrt_pos_of_pos (div_pos hz hp)
  refine (soft_le_envelope _ _ hw).trans (all_lower he hc hΔ hw.le ?_)
  rw [Real.sq_sqrt (div_pos hz hp).le,← mul_div_assoc,div_le_iff₀ hp]
  nlinarith

theorem oriented_endpoints (he : ∀ i j, i ∈ R j → E i j ∨ E j i)
    (hc : ∀ i j, E i j → i ∈ R j ∨ j ∈ R i) :
    allOrders R 0 = strict .complex E ∧
      Tendsto (allOrders R) (𝓝[>] 0) (𝓝 (soft .complex E)) := by
  have hΔ : ∀ i, (R i).card ≤ Fintype.card V := fun _ => card_le_univ _
  refine ⟨le_antisymm ?_ (all_lower he hc hΔ le_rfl (by simp)),?_⟩
  · simpa [strict] using all_upper hc (show (0:ℝ) ≤ 0 from le_rfl)
  have ht : Tendsto (fun z : ℝ => 2*Real.sqrt z) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Real.continuous_sqrt.continuousWithinAt
        (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto.const_mul (2:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_pos (by norm_num) (Real.sqrt_pos_of_pos hz)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((envelope_tendsto .complex E).comp ht) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact all_soft he hc hΔ hz
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact all_upper hc (le_of_lt hz)

end BoundaryDomains.Bounds.Oriented
