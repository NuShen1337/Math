import Theoretical.Foundations.GroupActions.Stationary
import Theoretical.Foundations.GroupActions.CharacterBound

/-! # A low rank disagreement implies a small displacement of a bounded relative form -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

theorem pull_rank (P Q X : Sq d) :
    (pull P X - pull Q X).rank ≤ 2*(P-Q).rank := by
  have he : pull P X - pull Q X = (P-Q)ᴴ*X*P + Qᴴ*X*(P-Q) := by
    rw [pull,pull,conjTranspose_sub]
    noncomm_ring
  rw [he,two_mul]
  refine (RankCost.add _ _).trans (Nat.add_le_add ?_ (rank_mul_le_right _ _))
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans (rank_conjTranspose _).le)

theorem offset_rank {A B : Sq d} (ha : A.PosDef) (hb : B.PosDef) :
    (offset A-offset B).rank ≤ (A-B).rank := by
  have hu := (isUnit_iff_isUnit_det _).mp (PosDef.one.add ha).isUnit
  have hv := (isUnit_iff_isUnit_det _).mp (PosDef.one.add hb).isUnit
  let X := (1+B)⁻¹-(1+A)⁻¹
  have ht : X = (1+B)⁻¹*(A-B)*(1+A)⁻¹ := by
    have he : A-B = (1+A)-(1+B) := by abel
    rw [he,mul_sub,Matrix.nonsing_inv_mul _ hv,sub_mul,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu,Matrix.mul_one,Matrix.one_mul]
  have he : offset A-offset B = (1+1 : Sq d)*X := by
    rw [add_mul,Matrix.one_mul]
    unfold X offset
    abel
  rw [he]
  apply (rank_mul_le_right _ _).trans
  rw [ht]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem pull_offset {ρ : G →* Sq d} (hρ : Isometric ρ) (g : G) (B : Sq d) :
    pull (ρ g) (offset B) = offset (pull (ρ g) B) := by
  have he : (1+pull (ρ g) B)⁻¹ = pull (ρ g) (1+B)⁻¹ := by
    have ht : 1+pull (ρ g) B = pull (ρ g) (1+B) := by rw [pull_add,hρ g]
    rw [ht,pull,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv (hρ.front g),
      Matrix.inv_eq_right_inv (hρ.back g),pull,Matrix.mul_assoc]
  rw [offset,pull_sub,pull_sub,hρ g,offset,he]

theorem near_offset [NeZero d] {ρ : G →* Sq d} (hρ : Isometric ρ) (g : G)
    {B N : Sq d} (hb : B.PosDef) (hN : pull N B = B)
    {δ : ℝ} (he : ((N-ρ g).rank : ℝ) ≤ 2*δ) :
    trSquare (offset B - pull (ρ g) (offset B)) ≤ 16*δ := by
  obtain ⟨hu,hn,_⟩ := offset_bounds hb
  have ht : ‖offset B - pull (ρ g) (offset B)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [pull_norm hρ g (offset B)])
  apply (trSquare_rank (hu.sub (pull_hermitian _ hu)) ht).trans
  rw [pull_offset hρ]
  have hl := offset_rank hb (pull_positive ((Group.isUnit g).map ρ) hb)
  have hk := pull_rank N (ρ g) B
  rw [hN] at hk
  have hx := (Nat.cast_le (α := ℝ)).mpr (hl.trans hk)
  push_cast at hx
  linarith

theorem near_transport [NeZero d] {ρ : G →* Sq d} (g : G)
    {A B J N : Sq d} (ha : Invariant ρ A) (hb : B.PosDef) (hN : pull N B = B)
    (hJ : IsUnit J) (he : pull J A = 1)
    {δ : ℝ} (hr : ((N-ρ g).rank : ℝ) ≤ 2*δ) :
    trSquare (offset (pull J B) - pull (transport ρ hJ g) (offset (pull J B))) ≤ 16*δ := by
  have hN' : pull (J⁻¹*N*J) (pull J B) = pull J B := invariant_change hJ hN
  refine near_offset (transported_isometric ha hJ he) g (pull_positive hJ hb) hN' ?_
  rw [transport_apply,← sub_mul,← mul_sub,similar_rank hJ]
  exact hr

end BoundaryDomains.Forms
