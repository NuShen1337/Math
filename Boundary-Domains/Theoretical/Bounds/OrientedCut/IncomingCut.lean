import Theoretical.Bounds.OrientedCut.LowRank

/-! # Projection tables from the low spectral spaces of incoming operators -/

noncomputable section
namespace BoundaryDomains.Bounds.Oriented

open Matrix Finset Spectral
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {R : V → Finset V}
  {d Δ : ℕ} {H A B : Square d} {P D : Table V d} {z w : ℝ}

theorem incoming_pos (R : V → Finset V) (h : ∀ i, 0 ≤ D i ∧ D i ≤ 1) (i : V) :
    (incoming R D i).PosSemidef := by
  exact nonneg_iff_posSemidef.mp
    (add_nonneg (sub_nonneg.mpr (h i).2) (sum_nonneg fun u _ => (h u).1))

theorem incoming_self (R : V → Finset V) (h : ∀ i, 0 ≤ D i ∧ D i ≤ 1) (i : V) :
    1 - D i ≤ incoming R D i :=
  le_add_of_nonneg_right (sum_nonneg fun u _ => (h u).1)

theorem incoming_edge (h : ∀ i, 0 ≤ D i ∧ D i ≤ 1) {u i : V} (he : u ∈ R i) :
    D u ≤ incoming R D i := by
  have hs : D u ≤ ∑ v ∈ R i, D v := single_le_sum (fun v _ => (h v).1) he
  exact hs.trans (le_add_of_nonneg_left (sub_nonneg.mpr (h i).2))

theorem edge_small (h : ∀ i, 0 ≤ D i ∧ D i ≤ 1) {u i : V} (he : u ∈ R i)
    (ha : IsProjection A) (hb : IsProjection B)
    (hu : ‖A*incoming R D u*A‖ ≤ z) (hi : ‖B*incoming R D i*B‖ ≤ z) :
    ‖A*B‖ ≤ 2*Real.sqrt z := by
  have hn := sub_nonneg.mpr (h u).2
  have ha' := (corner_bound ha hn (incoming_self R h u)).trans hu
  have hb' := (corner_bound hb (h u).1 (incoming_edge h he)).trans hi
  have h₁ := root_cross hn ha hb (sub_le_self 1 (h u).1) ha'
  have h₂ := root_cross (h u).1 hb ha (h u).2 hb'
  rw [← l2_opNorm_conjTranspose,conjTranspose_mul,conjTranspose_mul,ha.hermitian,hb.hermitian,
    (nonneg_iff_posSemidef.mp (h u).1).isHermitian.eq,← Matrix.mul_assoc] at h₂
  have hsum : A*B = A*(1-D u)*B + A*D u*B := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sub_add_cancel]
  rw [hsum,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem recover (h : ∀ i, 0 ≤ D i ∧ D i ≤ 1)
    (hc : ∀ i j, E i j → i ∈ R j ∨ j ∈ R i) (hz : 0 ≤ z) :
    ∃ P : Table V d, Fits .complex E (2*Real.sqrt z) P ∧
      ∀ i, (P i).rank = lowCount (incoming_pos R h i) z := by
  choose P hp hr hl using fun i => low_space (incoming_pos R h i) hz
  refine ⟨P,⟨hp,fun _ _ _ => by simp [Coeff.admits],?_⟩,hr⟩
  intro i j hij
  rcases hc i j hij with he|he
  · exact edge_small h he (hp i) (hp j) (hl i) (hl j)
  · rw [norm_reverse (hp i) (hp j)]
    exact edge_small h he (hp j) (hp i) (hl j) (hl i)

end BoundaryDomains.Bounds.Oriented
