import Paper.Bounds.Weights.RowCopies

/-! # From a trace test at every internal edge to the weighted certificate -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k r m n : ℕ} {K : Type} [RCLike K] {B : Block ℝ k k} {d ε t A : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem op_trace {U V : Block K m r} (he : ‖Uᴴ * V - 1‖ ≤ ε) :
    (r:ℝ)*(1-ε) ≤ pair 1 (Uᴴ * V) := by
  have hi : energy (1 : Block K r r) = r := by simp [energy,pair]
  have ht := (trace_le ((1 : Block K r r) - Uᴴ * V)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_rev ..).le.trans he) (Nat.cast_nonneg _))
  rw [pair_sub,← energy,hi] at ht
  linarith

theorem projection_error {U V : Block K m r} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (ht : (r:ℝ)*(1-ε) ≤ pair 1 (Uᴴ * V)) :
    energy (U * Uᴴ - V * Vᴴ) ≤ (r:ℝ)*(4*ε) := by
  obtain ⟨hp,hr⟩ := frame_projection hu
  obtain ⟨hq,hs⟩ := frame_projection hv
  rw [energy_diff,projection_energy hp,projection_energy hq,hr,hs,frame_overlap hu]
  have hi : energy (1 : Block K r r) = r := by simp [energy,pair]
  have h := energy_nonneg ((1 : Block K r r) - Uᴴ * V)
  rw [energy_diff,hi] at h
  linarith

theorem trace_obstruction (hk : 0 < k) (hr : 0 < r)
    (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) (he : 0 ≤ ε)
    (hx : ∀ i, Expansion (copies w i) (T i) (1/10) 20)
    (Y : Fin k → CopyIndex k → Block K m r) (hy : ∀ i a, (Y i a)ᴴ * Y i a = 1)
    (hi : ∀ i e, e ∈ T i → (r:ℝ)*(1-ε) ≤ pair 1 ((Y i e.1)ᴴ * Y i e.2))
    (ho : ∀ i j l, l < w i j → (Y i ⟨j,l⟩)ᴴ * Y j ⟨i,l⟩ = 0) :
    (r:ℝ)*k*d/(B.trace + ((k:ℝ)*d-B.trace)*(24*4000*20*ε)) ≤ m := by
  have ht (i) : Poincare (copies w i) (T i) 4000 := by
    have h := (hx i).poincare
    norm_num at h
    exact h
  rw [show 24*4000*20*ε = 6*(4000*20*(4*ε))+3*0 by ring]
  apply weighted_certificate hk hr hb hd hd' hw (by norm_num) (by norm_num)
    (by positivity) le_rfl T ht (fun i => (hx i).count)
    (fun i a => Y i a * (Y i a)ᴴ)
  · exact fun i a => frame_projection (hy i a)
  · exact fun i e h => projection_error (hy _ _) (hy _ _) (hi i e h)
  · intro i j l h
    rw [frame_overlap (hy _ _),ho _ _ _ h,mul_zero,(energy_zero _).mpr rfl]

end BoundaryDomains.Bounds.Weighted
