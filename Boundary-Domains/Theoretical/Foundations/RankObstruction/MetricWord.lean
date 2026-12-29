import Theoretical.Foundations.RankObstruction.MetricClip

/-! # An expanding eigenvalue of the word is costly in a single choice of coordinates -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
open RankCost

variable {d : ℕ} {ι : Type*}

theorem similar_rank {J : Sq d} (hJ : IsUnit J) (X : Sq d) :
    (J⁻¹*X*J).rank = X.rank := by
  have hj := (isUnit_iff_isUnit_det _).mp hJ
  have hi : IsUnit J⁻¹ := (IsUnit.mul_iff.mp
    (show IsUnit (J⁻¹*J) by rw [Matrix.nonsing_inv_mul _ hj]; exact isUnit_one)).1
  rw [rank_mul_eq_left_of_isUnit_det _ _ hj,
    rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hi)]

theorem similar_word {J : Sq d} (hJ : IsUnit J) (X : ι → Sq d) (w : List ι) :
    (w.map (fun i => J⁻¹*X i*J)).prod = J⁻¹*(w.map X).prod*J := by
  have hj := (isUnit_iff_isUnit_det _).mp hJ
  induction w with
  | nil => simp [Matrix.nonsing_inv_mul _ hj]
  | cons i w ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ J J⁻¹,
      Matrix.mul_nonsing_inv _ hj,Matrix.mul_one,Matrix.mul_assoc _ (X i)]

theorem similar_shift {J : Sq d} (hJ : IsUnit J) (X : ι → Sq d) (w : List ι) (a : ℂ) :
    (shifted a (w.map (fun i => J⁻¹*X i*J)).prod).rank =
      (shifted a (w.map X).prod).rank := by
  rw [similar_word hJ,← similar_rank hJ (shifted a (w.map X).prod)]
  unfold shifted
  rw [mul_sub,sub_mul,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hJ)]

theorem invariant_change {J N B : Sq d} (hJ : IsUnit J) (h : Nᴴ*B*N=B) :
    (J⁻¹*N*J)ᴴ * (Jᴴ*B*J) * (J⁻¹*N*J) = Jᴴ*B*J := by
  have he := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hJ)
  calc
    _ = (J * (J⁻¹*N*J))ᴴ * B * (J * (J⁻¹*N*J)) := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = Jᴴ*(Nᴴ*B*N)*J := by
      rw [← Matrix.mul_assoc J,← Matrix.mul_assoc J,he,Matrix.one_mul]
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [h]

theorem metric_letter [NeZero d] {A B N X J : Sq d} (hB : B.PosDef)
    (hj : IsUnit J) (hA : Jᴴ*A*J=1) (h : Nᴴ*B*N=B) {r : ℝ} (hr : 1 < r) :
    ∃ M : Sq d, ‖M‖ ≤ (r+1)/(r-1) ∧
      ((J⁻¹*X*J-M).rank : ℝ) ≤ (X-N).rank + 2*r^2 * energy A B := by
  have hp := hB.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hj)
  obtain ⟨M,hM,hm⟩ := form_approximation hp (invariant_change hj h) hr
  have he := energy_congr hj A B
  rw [hA] at he
  rw [he] at hm
  refine ⟨M,hM,?_⟩
  have hx := RankCost.triangle (J⁻¹*X*J) (J⁻¹*N*J) M
  rw [← sub_mul,← mul_sub,similar_rank hj] at hx
  exact (Nat.cast_le.mpr hx).trans (by rw [Nat.cast_add]; exact add_le_add le_rfl hm)

theorem metric_word [NeZero d] (X : ι → Sq d) (w : List ι) (hw : 1 ≤ w.length)
    {A : Sq d} (hA : A.PosDef) {delta E : ℝ}
    (h : ∀ i, ∃ N B : Sq d, B.PosDef ∧ Nᴴ*B*N=B ∧
      ((X i-N).rank : ℝ) ≤ delta ∧ energy A B ≤ E)
    {a : ℂ} (ha : 3/2 ≤ ‖a‖) :
    (d:ℝ) ≤ (shifted a (w.map X).prod).rank +
      w.length * (delta + 2*(16*(w.length:ℝ))^2 * E) := by
  obtain ⟨J,hj,he⟩ := congruence_normalizer hA
  have hr : 1 < 16*(w.length:ℝ) := by
    have hx : (1:ℝ) ≤ w.length := by exact_mod_cast hw
    linarith
  have hh (i : ι) : ∃ M : Sq d, ‖M‖ ≤ (16*(w.length:ℝ)+1)/(16*w.length-1) ∧
      ((J⁻¹*X i*J-M).rank : ℝ) ≤ delta + 2*(16*(w.length:ℝ))^2 * E := by
    obtain ⟨N,B,hB,hn,hd,hE⟩ := h i
    obtain ⟨M,hM,hm⟩ := metric_letter (X := X i) hB hj he hn hr
    exact ⟨M,hM,hm.trans (add_le_add hd (mul_le_mul_of_nonneg_left hE (by positivity)))⟩
  choose M hm hn using hh
  rw [← similar_shift hj]
  exact word_shift _ M w hw (fun i _ => hn i) (fun i _ => hm i) ha

theorem metric_limit [NeZero d] (X : ι → Sq d) (w : List ι) (hw : 1 ≤ w.length)
    {delta : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∃ A : Sq d, A.PosDef ∧
      ∀ i, ∃ N B : Sq d, B.PosDef ∧ Nᴴ*B*N=B ∧
      ((X i-N).rank : ℝ) ≤ delta ∧ energy A B ≤ 2^42*(delta+η))
    {a : ℂ} (ha : 3/2 ≤ ‖a‖) :
    (d:ℝ) ≤ (shifted a (w.map X).prod).rank + wordConstant w.length * delta := by
  by_contra! hb
  let C := (wordConstant w.length : ℝ)
  have hc : 0 < C := by
    have hl : (0:ℝ) < w.length := by exact_mod_cast hw
    unfold C wordConstant
    push_cast
    positivity
  let η := ((d:ℝ) - (shifted a (w.map X).prod).rank - C*delta)/(2*C)
  have ht : 0 < η := div_pos (by unfold C; linarith) (by positivity)
  obtain ⟨A,hA,hg⟩ := h η ht
  have hv := metric_word X w hw hA hg ha
  have hz : η*(2*C) = (d:ℝ) - (shifted a (w.map X).prod).rank - C*delta :=
    div_mul_cancel₀ _ (by positivity)
  have hn : (0:ℝ) ≤ w.length := by positivity
  have hh := mul_nonneg hn ht.le
  unfold C wordConstant at hz
  unfold wordConstant at hb
  push_cast at hz hb
  linarith

theorem word_expansion [NeZero d] (X : ι → Sq d) (w : List ι) (hw : 1 ≤ w.length)
    {e n : ℕ} (hn : 0 < n)
    (h : ∀ (σ : ℂ ≃+* ℂ) (η : ℝ), 0 < η → ∃ A : Sq d, A.PosDef ∧
      ∀ i, ∃ N B : Sq d, B.PosDef ∧ Nᴴ*B*N=B ∧
      ((σ.toRingHom.mapMatrix (X i)-N).rank : ℝ) ≤ (e:ℝ)/n ∧
        energy A B ≤ 2^42*((e:ℝ)/n+η)) :
    ExpansionBound (w.map X).prod (wordConstant w.length * e / n) := by
  intro σ a ha
  have hw' := metric_limit (fun i => σ.toRingHom.mapMatrix (X i)) w hw (h σ) ha
  rw [map_list_prod,List.map_map]
  by_cases hb : d ≤ (shifted a (w.map (fun i => σ.toRingHom.mapMatrix (X i))).prod).rank
  · exact hb.trans (Nat.le_add_right _ _)
  let r := (shifted a (w.map (fun i => σ.toRingHom.mapMatrix (X i))).prod).rank
  have hd : r ≤ d := le_of_not_ge hb
  have he : ((d-r:ℕ):ℝ) ≤ ((wordConstant w.length*e : ℕ):ℝ)/n := by
    rw [Nat.cast_sub hd,Nat.cast_mul,mul_div_assoc]
    change (d:ℝ) ≤ (r:ℝ) + _ at hw'
    linarith
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (d-r)*n ≤ wordConstant w.length*e := by exact_mod_cast (le_div_iff₀ hp).mp he
  have hc' := (Nat.le_div_iff_mul_le hn).mpr hc
  change d ≤ r + _
  omega

end BoundaryDomains.Forms
