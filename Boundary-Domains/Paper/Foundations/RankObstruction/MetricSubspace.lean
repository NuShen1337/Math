import Theoretical.Foundations.RankObstruction.WordPullback
import Theoretical.Foundations.HermitianForms.CutoffPair

/-! # The common subspace for a metric word and the spectral version of the pair estimate -/

noncomputable section
namespace BoundaryDomains.Forms

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix RankCost
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {ι : Type*}
open Module

theorem cutoff_pair {A B : Sq d} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (U : Frame d) {a : Fin d → ℝ} (ha : ∀ i, a i < 1)
    (hs : A+B+resolve U a=1) :
    trSquare ((B-A) * resolve U (fun i => 1/(1-a i))) ≤
      9*trSquare (B-A) + 18*(∑ i, (a i-1/3)^2) := by
  let J := (U : Sq d)*scaling a
  have hJ : Jᴴ * (A+B) * J = 1 := by
    rw [eq_sub_of_add_eq hs]
    exact (scale_basis U ha).2
  obtain ⟨hp,hm⟩ := relative_positive hA hB hJ
  have hx := hB.isHermitian.sub hA.isHermitian
  have hy : (Jᴴ * (B-A) * J).IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,hx.eq,Matrix.mul_assoc]
  have hv := cutoff_energy hy hp hm a ha
  have he : J * Jᴴ = resolve U (fun i => 1/(1-a i)) := (scale_basis U ha).1
  rw [square_conjugate,he] at hv
  exact hv.trans_eq (congrArg (fun t => 9*t+18*(∑ i, (a i-1/3)^2)) (scaled_sum U ha hx))

theorem metric_pullback [NeZero d] (X : ι → Sq d) (w : List ι) (hw : 1 ≤ w.length)
    {A : Sq d} (hA : A.PosDef) {δ η : ℝ} (hη : 0 < η)
    (h : ∀ i, ∃ N B : Sq d, B.PosDef ∧ Nᴴ*B*N=B ∧
      ((X i-N).rank : ℝ) ≤ δ ∧ energy A B ≤ 2^42*(δ+η)) :
    ∃ (J : Sq d) (L : Submodule ℂ (Fin d → ℂ)), IsUnit J ∧ Jᴴ*A*J=1 ∧
      (d:ℝ) ≤ finrank ℂ L + (w.length:ℝ)*(1+2^51*(w.length:ℝ)^2)*(δ+η) ∧
      ∀ x ∈ L, ‖WithLp.toLp 2 ((J⁻¹*(w.map X).prod*J) *ᵥ x)‖ ≤
        Real.exp (1/4)*‖WithLp.toLp 2 x‖ := by
  obtain ⟨J,hj,he⟩ := congruence_normalizer hA
  have hw' : (1:ℝ) ≤ w.length := by exact_mod_cast hw
  have hr : 1 < 16*(w.length:ℝ) := by linarith
  let U (i : ι) := J⁻¹*X i*J
  let b : ℝ := (16*(w.length:ℝ)+1)/(16*w.length-1)
  let c : ℝ := (1+2^51*(w.length:ℝ)^2)*(δ+η)
  have hh (i : ι) : ∃ M : Sq d, ‖M‖ ≤ b ∧ ((U i-M).rank : ℝ) ≤ c := by
    obtain ⟨N,B,hB,hn,hd,hE⟩ := h i
    obtain ⟨M,hM,hm⟩ := metric_letter (X := X i) hB hj he hn hr
    refine ⟨M,hM,hm.trans ((add_le_add hd (mul_le_mul_of_nonneg_left hE (by positivity))).trans ?_)⟩
    unfold c
    linarith
  choose M hm hn using hh
  have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  obtain ⟨L,hL,hx⟩ := word_on_subspace U M w hb (fun i _ => hn i) (fun i _ => hm i)
  refine ⟨J,L,hj,he,?_,?_⟩
  · rw [mul_assoc (w.length:ℝ)]
    exact hL
  · intro x hx'
    rw [← similar_word hj]
    exact (hx [] w rfl x hx').trans (mul_le_mul_of_nonneg_right
      (exponential_budget hw).1 (norm_nonneg _))

end BoundaryDomains.Forms
