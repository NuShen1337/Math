import Statement.Bounds.ShiftChains.ShiftData
import Theoretical.Bounds.ExactTests.SingularShift

/-! # The singular shift preserves the equations and decreases support rank -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Classical

variable {K : Type} [RCLike K] {d q : ℕ} {A B : selfAdjoint (Block K d d)}

theorem top_of_singular {H : Block K d d} (hh : H.IsHermitian)
    (hp : (1-H).PosSemidef) (hr : (1-H).rank < d) :
    IsGreatest (Set.range hh.eigenvalues) 1 := by
  let U := hh.eigenvectorUnitary
  let z : Fin d → K := fun i => ((1 - hh.eigenvalues i : ℝ) : K)
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have he : U.valᴴ*(1-H)*U.val = diagonal z := by
    have e : H = U.val * diagonal (RCLike.ofReal ∘ hh.eigenvalues) * U.valᴴ :=
      hh.spectral_theorem
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hU,e,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hU,Matrix.one_mul,Matrix.mul_assoc,hU,Matrix.mul_one]
    ext i j
    simp [diagonal_apply,Matrix.one_apply,z]
    split <;> simp
  have hd := hp.conjTranspose_mul_mul_same U.val
  rw [he,posSemidef_diagonal_iff] at hd
  have hr' : (diagonal z).rank < d := by
    rw [← he]
    exact (rank_mul_le_left _ _).trans_lt ((rank_mul_le_right _ _).trans_lt hr)
  have h0 : ∃ i, z i = 0 := by
    by_contra! hn
    rw [rank_diagonal,Fintype.card_subtype] at hr'
    simp [hn] at hr'
  obtain ⟨i,hi⟩ := h0
  constructor
  · refine ⟨i,?_⟩
    exact (sub_eq_zero.mp (RCLike.ofReal_eq_zero.mp hi)).symm
  · rintro _ ⟨j,rfl⟩
    exact sub_nonneg.mp (RCLike.ofReal_nonneg.mp (hd j))

theorem step_rank (h : supportStep A B) : B.val.PosSemidef ∧ B.val.rank < A.val.rank := by
  obtain ⟨F,H,_,_,_,_,_,hp,hr,hb⟩ := h
  rw [hb]
  exact ⟨hp.mul_mul_conjTranspose_same F,
    (rank_mul_le_left _ _).trans_lt ((rank_mul_le_right _ _).trans_lt hr)⟩

theorem kernel_step (L : Block K d d →ₗ[ℝ] (Fin q → ℝ))
    {F : Block K d A.val.rank} (hF : A.val = F*Fᴴ)
    {H : Block K A.val.rank A.val.rank} (hh : H.IsHermitian)
    (hn : H ≠ 0) (hz : L (F*H*Fᴴ) = 0) :
    ∃ B, supportStep A B ∧ L B.val = L A.val := by
  obtain ⟨c,hp,hr⟩ := singular_shift hh hn
  have hf : F.rank = A.val.rank := by
    apply le_antisymm
    · simpa using rank_le_card_width F
    · exact (congrArg Matrix.rank hF).trans_le (rank_mul_le_left _ _)
  have hc : (c • H).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,hh.eq]
  have hne : c • H ≠ 0 := by
    intro he
    rw [he,sub_zero,rank_one,Fintype.card_fin] at hr
    exact (lt_irrefl _ hr)
  let B : selfAdjoint (Block K d d) :=
    ⟨F*(1-c • H)*Fᴴ,(hp.mul_mul_conjTranspose_same F).isHermitian.isSelfAdjoint⟩
  refine ⟨B,⟨F,c • H,hc,hF,hf,hne,top_of_singular hc hp hr,hp,hr,rfl⟩,?_⟩
  change L (F*(1-c • H)*Fᴴ) = _
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
    map_sub,map_smul,hz,smul_zero,sub_zero,← hF]

end BoundaryDomains.Bounds.Reduction
