import Theoretical.Bounds.OrientedCut.TransferCut

/-! # Both comparisons for the oriented positive-contraction test -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset Spectral
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {R : V → Finset V}
  {d Δ : ℕ} {H A B : Square d} {P D : Table V d} {z w : ℝ}

variable [Fintype V]

theorem readings_nonempty (R : V → Finset V) (d : ℕ) (z : ℝ) :
    (readings R d z).Nonempty := by
  let D : Table V d := fun _ => 1
  have h : ∀ i, 0 ≤ D i ∧ D i ≤ 1 := fun _ => projection_interval (projection_one d)
  exact ⟨_,D,h,incoming_pos R h,rfl⟩

theorem upper_reading (hc : ∀ i j, E i j → i ∈ R j ∨ j ∈ R i) (hz : 0 ≤ z)
    {x : ℝ} (hx : x ∈ readings R d z) :
    x ≤ optimum .complex E d (2*Real.sqrt z) := by
  obtain ⟨D,hD,h,rfl⟩ := hx
  obtain ⟨P,hp,hr⟩ := recover hD hc hz
  have he : totalRank P = ∑ i, lowCount (h i) z := sum_congr rfl (fun i _ => hr i)
  rw [← he]
  exact hp.le_optimum

theorem value_upper (hc : ∀ i j, E i j → i ∈ R j ∨ j ∈ R i) (hz : 0 ≤ z) (d : ℕ) :
    value R d z ≤ optimum .complex E d (2*Real.sqrt z) :=
  csSup_le (readings_nonempty R _ _) (fun _ h => upper_reading hc hz h)

theorem value_lower (he : ∀ i j, i ∈ R j → E i j ∨ E j i)
    (hc : ∀ i j, E i j → i ∈ R j ∨ j ∈ R i) (hΔ : ∀ i, (R i).card ≤ Δ)
    (hw : 0 ≤ w) (ht : (Δ:ℝ)*w^2 ≤ z) (d : ℕ) :
    optimum .complex E d w ≤ value R d z := by
  have hz : 0 ≤ z := (by positivity : 0 ≤ (Δ:ℝ)*w^2).trans ht
  obtain ⟨P,hP,hv⟩ := optimum_attained .complex E d hw
  have hp := fun i => projection_interval (hP.proj i)
  let a := incoming_pos R hp
  have ha : totalRank P ≤ ∑ i, lowCount (a i) z :=
    sum_le_sum fun i _ => rank_transfer hP he hΔ ht i
  rw [← hv]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (Nat.cast_nonneg d)).trans ?_
  exact le_csSup ⟨_,fun _ h => upper_reading hc hz h⟩ ⟨P,hp,a,rfl⟩

theorem oriented_inequalities (he : ∀ i j, i ∈ R j → E i j ∨ E j i)
    (hc : ∀ i j, E i j → i ∈ R j ∨ j ∈ R i) (hΔ : ∀ i, (R i).card ≤ Δ)
    (d : ℕ) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    optimum .complex E d w ≤ value R d ((Δ:ℝ)*w^2) ∧
      value R d z ≤ optimum .complex E d (2*Real.sqrt z) ∧
      value R d 0 = optimum .complex E d 0 := by
  refine ⟨value_lower he hc hΔ hw le_rfl d,value_upper hc hz d,le_antisymm ?_ ?_⟩
  · simpa using value_upper hc (show (0:ℝ) ≤ 0 from le_rfl) d
  · exact value_lower he hc hΔ le_rfl (by simp) d

end BoundaryDomains.Bounds.Oriented
