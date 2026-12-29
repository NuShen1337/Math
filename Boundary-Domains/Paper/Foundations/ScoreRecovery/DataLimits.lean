import Paper.Foundations.ScoreRecovery.ResidualQuota

/-! # Normalized losses and individual ranks along arbitrary saturating sequences -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n : ℕ} {V J : Type} {F : Coeff} {z : ℝ}

variable [Fintype J] [Fintype V] {L : J → Row V}
variable {P : Table (Node L) d} {X : Table J d}

theorem rank_window (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (hz : 0 ≤ z) (ht : z ≤ 1/32768) (hd : 0 < d)
    {s : ℝ} (hs : s ≤ score (Sum.elim P X ∘ globalName L)) :
    let δ := (globalQuota L:ℝ)-s
    (globalLoss L P:ℝ)/d ≤ δ ∧ ∀ j,
    (1-δ)/11 ≤ ((X j).rank:ℝ)/d ∧ ((X j).rank:ℝ)/d ≤ 1/11 + 51362*δ := by
  have hpos : 0 < (d:ℝ) := by positivity
  rw [score,le_div_iff₀ hpos] at hs
  have hc := missing_payment h hz ht
  have hg : (globalLoss L P:ℝ) ≤ ((globalQuota L:ℝ)-s)*d := by
    have hh : (totalRank (Sum.elim P X ∘ globalName L):ℝ) + globalLoss L P ≤
        (globalQuota L:ℝ)*d := by exact_mod_cast hc
    linarith
  refine ⟨(div_le_iff₀ hpos).mpr hg,?_⟩
  intro j
  have h₁ : (totalRank (Sum.elim P X ∘ globalName L):ℝ) + d ≤
      (globalQuota L:ℝ)*d + 11*(X j).rank := by exact_mod_cast missing_trial h hz ht j
  have h₂ : 11*((X j).rank:ℝ) ≤ d + 564982*(globalLoss L P:ℝ) := by
    exact_mod_cast data_bound_raw h hz ht j
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  rw [div_le_iff₀ hpos]
  linarith

theorem near_saturation (L : J → Row V)
    {d : ℕ → ℕ} {z s : ℕ → ℝ} {P : ∀ i, Table (Node L) (d i)} {X : ∀ i, Table J (d i)}
    (h : ∀ i, Fits F (sharpEdge L) (z i) (Sum.elim (P i) (X i)))
    (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 ≤ z i) (ht : Tendsto z atTop (𝓝 0))
    (hr : ∀ i, s i ≤ score (Sum.elim (P i) (X i) ∘ globalName L))
    (hs : Tendsto s atTop (𝓝 (globalQuota L:ℝ))) :
    Tendsto (fun i => (globalLoss L (P i):ℝ)/d i) atTop (𝓝 0) ∧
    (∀ b, Tendsto (fun i => (markLost (setup L).layout (P i) b:ℝ)/d i) atTop (𝓝 0)) ∧
    ∀ j, Tendsto (fun i => (((X i j).rank:ℝ)/d i)) atTop (𝓝 (1/11:ℝ)) := by
  let δ := fun i => (globalQuota L:ℝ) - s i
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (globalQuota L:ℝ))).sub hs
  have he := (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/32768))).mono
    (fun i hi => rank_window (h i) (hz i) hi (hd i) (hr i))
  have hc : Tendsto (fun i => (globalLoss L (P i):ℝ)/d i) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ
      (Eventually.of_forall fun i => by positivity) (he.mono fun _ hi => hi.1)
  refine ⟨hc,?_,?_⟩
  · intro b
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => by positivity) (fun i => ?_)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (single_le_sum (f := markLost (setup L).layout (P i))
      (fun _ _ => Nat.zero_le _) (mem_univ b))
  intro j
  have hlo : Tendsto (fun i => (1-δ i)/11) atTop (𝓝 (1/11:ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hδ).div_const 11
  have hhi : Tendsto (fun i => 1/11 + 51362*δ i) atTop (𝓝 (1/11:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1/11:ℝ))).add (hδ.const_mul 51362)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (he.mono fun _ hi => (hi.2 j).1) (he.mono fun _ hi => (hi.2 j).2)

end BoundaryDomains.Compiler
