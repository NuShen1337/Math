import Statement.Bounds.Geometry.MetricData
import Theoretical.Bounds.Weights.GramLower

/-! # Recovering a one-column Gram table from actual output distances -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] {p d m k : ℕ} {γ ε : ℝ}

theorem signedWeights_zero (p : ℕ) (γ : ℝ) :
    ∑ i, signedWeights p γ i = 0 := by
  simp [Fintype.sum_sum_type,signedWeights]

theorem signedWeights_norm (hp : 0 < p) (hγ : 0 < γ) :
    ∑ i, |signedWeights p γ i| = 2 / Real.sqrt γ := by
  have hs : 0 < Real.sqrt γ := by positivity
  simp [Fintype.sum_sum_type,signedWeights,abs_of_pos hs]
  field_simp
  ring

/-- Private coordinates need only have zero sum in each sign class. -/
theorem bary_signed (hp : 0 < p) (hγ : 0 < γ)
    (u : Block ℝ d 1) (Z W : Fin p → Block ℝ d 1)
    (hz : ∑ j, Z j = 0) (hw : ∑ j, W j = 0) :
    bary (signedWeights p γ) (Sum.elim
      (fun j => (Real.sqrt γ/2) • u + Z j)
      (fun j => (-(Real.sqrt γ/2)) • u + W j)) = u := by
  have hs : 0 < Real.sqrt γ := by positivity
  rw [bary,Fintype.sum_sum_type]
  simp only [signedWeights,Sum.elim_inl,Sum.elim_inr,← Finset.smul_sum,
    Finset.sum_add_distrib,hz,hw,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  simp only [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,← add_smul]
  suffices he : 1/((p:ℝ)*Real.sqrt γ)*((Real.sqrt γ/2)*(p:ℝ)) +
      -(1/((p:ℝ)*Real.sqrt γ))*((-(Real.sqrt γ/2))*(p:ℝ)) = 1 by rw [he,one_smul]
  field_simp
  ring

variable {w : ι → ℝ} {X Y : ι → Block ℝ d 1} {U V : ι → Block ℝ m 1}

theorem bary_pair (hw : ∑ i, w i = 0) (X Y : ι → Block ℝ d 1) :
    pair (bary w X) (bary w Y) =
      -(1/2:ℝ) * ∑ i, w i * ∑ j, w j * energy (X i - Y j) := by
  have h₁ (A : Block ℝ d 1) :
      ∑ j, w j * energy (A - Y j) =
        ∑ j, w j * energy (Y j) - 2*pair A (bary w Y) := by
    have hs (j : ι) : w j * energy (A - Y j) =
        w j * energy A + w j * energy (Y j) - 2 * (w j * pair A (Y j)) := by
      rw [energy_diff]
      ring
    simp_rw [hs,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,hw,zero_mul,zero_add,bary,pair_sum,pair_smul]
  have h₂ (i : ι) : w i * ∑ j, w j * energy (X i - Y j) =
      w i * (∑ j, w j * energy (Y j)) - 2 * pair (bary w Y) (w i • X i) := by
    rw [h₁,pair_smul,pair_comm]
    ring
  simp_rw [h₂,Finset.sum_sub_distrib,← Finset.sum_mul,hw,zero_mul,← Finset.mul_sum,← pair_sum]
  rw [pair_comm]
  unfold bary
  ring

theorem SameDistances.read (h : SameDistances X Y U V) (hw : ∑ i, w i = 0) :
    pair (bary w U) (bary w V) = pair (bary w X) (bary w Y) := by
  rw [bary_pair hw,bary_pair hw]
  simp_rw [show ∀ i j, energy (U i - V j) = energy (X i - Y j) from h]

theorem SoftDistances.square_error {ι : Type*} {X Y : ι → Block ℝ d 1}
    {U V : ι → Block ℝ m 1} (h : SoftDistances X Y U V ε)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (i j : ι) :
    |energy (U i - V j) - energy (X i - Y j)| ≤ 6*ε := by
  obtain ⟨hl,hu,hv⟩ := h i j
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  have ha : (1+ε)^2 ≤ 1+3*ε := by nlinarith
  have hb := mul_le_mul_of_nonneg_right ha (energy_nonneg (X i-Y j))
  nlinarith

theorem SoftDistances.read (h : SoftDistances X Y U V ε)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hw : ∑ i, w i = 0) :
    |pair (bary w U) (bary w V) - pair (bary w X) (bary w Y)| ≤
      3*ε*(∑ i, |w i|)^2 := by
  have hb (i : ι) :
      |(∑ j, w j * energy (U i - V j)) - ∑ j, w j * energy (X i - Y j)| ≤
        (∑ j, |w j|) * (6*ε) := by
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (h.square_error he he' i j) (abs_nonneg _)
  rw [bary_pair hw,bary_pair hw,← mul_sub,abs_mul,abs_neg,abs_of_nonneg
    (by norm_num : (0:ℝ) ≤ 1/2),← Finset.sum_sub_distrib]
  have hc (i : ι) :
      |w i * (∑ j, w j * energy (U i - V j)) - w i * (∑ j, w j * energy (X i - Y j))| ≤
        |w i| * ((∑ j, |w j|) * (6*ε)) := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => hc i))) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [← Finset.sum_mul]
  exact le_of_eq (by ring)

theorem signed_error {X Y : Fin p ⊕ Fin p → Block ℝ d 1} {U V : Fin p ⊕ Fin p → Block ℝ m 1}
    (hp : 0 < p) (hγ : 0 < γ) (he : 0 ≤ ε) (he' : ε ≤ 1) (h : SoftDistances X Y U V ε) :
    |pair (bary (signedWeights p γ) U) (bary (signedWeights p γ) V) -
      pair (bary (signedWeights p γ) X) (bary (signedWeights p γ) Y)| ≤ 12 * ε / γ := by
  refine (h.read he he' (signedWeights_zero _ _)).trans_eq ?_
  rw [signedWeights_norm hp hγ,div_pow,Real.sq_sqrt hγ.le]
  ring

theorem column_overlap (A B : Block ℝ m 1) : energy (Aᴴ * B) = pair A B ^ 2 := by
  rw [energy_entries]
  simp [pair,trace]

theorem unit_column {A : Block ℝ m 1} (ha : pair A A = 1) : Aᴴ * A = 1 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  simpa [pair,trace] using ha

variable {T : Fin k → Finset (Fin k × Fin k)} {C D : ℝ}

/-- One output space, exact distances inside each port and across the
matching, and squared length inequalities on the soft tests. -/
theorem ClusterTests.metric_lower (ht : ClusterTests T C D)
    (hp : 0 < p) (hγ : 0 < γ) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (X : Fin k → Fin k → (Fin p ⊕ Fin p) → Block ℝ d 1)
    (Y : Fin k → Fin k → (Fin p ⊕ Fin p) → Block ℝ m 1)
    (hx : ∀ i j, i ≠ j → pair (bary (signedWeights p γ) (X i j))
      (bary (signedWeights p γ) (X i j)) = 1)
    (hi : ∀ i e, e ∈ T i → pair (bary (signedWeights p γ) (X i e.1))
      (bary (signedWeights p γ) (X i e.2)) = 1)
    (ho : ∀ i j, i ≠ j → pair (bary (signedWeights p γ) (X i j))
      (bary (signedWeights p γ) (X j i)) = 0)
    (hard : ∀ i j, i ≠ j → SameDistances (X i j) (X i j) (Y i j) (Y i j))
    (outer : ∀ i j, i ≠ j → SameDistances (X i j) (X j i) (Y i j) (Y j i))
    (inner : ∀ i e, e ∈ T i → SoftDistances (X i e.1) (X i e.2) (Y i e.1) (Y i e.2) ε) :
    (k:ℝ) / (1 + (k-1:ℝ) * (288*C*D*ε/γ)) ≤ m := by
  let w := signedWeights p γ
  let Z := fun i j => bary w (Y i j)
  have hw : ∑ a, w a = 0 := signedWeights_zero _ _
  have hu (i j) (hn : i ≠ j) : (Z i j)ᴴ * Z i j = 1 :=
    unit_column (((hard i j hn).read hw).trans (hx i j hn))
  have hout (i j) (hn : i ≠ j) : energy ((Z i j)ᴴ * Z j i) = 0 := by
    have h : pair (Z i j) (Z j i) = 0 := ((outer i j hn).read hw).trans (ho i j hn)
    rw [column_overlap,h]
    norm_num
  have hin (i e) (heT : e ∈ T i) :
      ((1:ℕ):ℝ)*(1-24*ε/γ) ≤ energy ((Z i e.1)ᴴ * Z i e.2) := by
    have h := signed_error hp hγ he he' (inner i e heT)
    rw [hi i e heT] at h
    change |pair (Z i e.1) (Z i e.2) - 1| ≤ 12*ε/γ at h
    rw [column_overlap,Nat.cast_one,one_mul,show 24*ε/γ = 2*(12*ε/γ) by ring]
    nlinarith [(abs_le.mp h).1,sq_nonneg (pair (Z i e.1) (Z i e.2)-1)]
  have h := ht.overlap_lower Z Nat.one_pos (show 0 ≤ 24*ε/γ by positivity) hu hin hout
  rwa [Nat.cast_one,mul_one,show 12*C*D*(24*ε/γ) = 288*C*D*ε/γ by ring] at h

end BoundaryDomains.Bounds
