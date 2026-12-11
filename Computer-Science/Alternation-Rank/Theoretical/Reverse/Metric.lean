import Paper.Score

namespace NPOracle

/-- The integer decoding at the center of public-threshold mixing. Each threshold
uses the same number of random tapes, the first v+1 thresholds accept all of them,
and the soundness counts of the remaining thresholds sum to less than one batch. -/
theorem public_threshold_decode {thresholds tapes : Nat} (v : Fin thresholds)
    (counts : Fin thresholds → Nat)
    (perfect : ∀ k, k ≤ v → counts k = tapes)
    (low : total (fun k => if v < k then counts k else 0) < tapes) :
    total counts / tapes - 1 = v.val := by
  have hsplit : counts = fun k =>
      (if k.val < v.val + 1 then tapes else 0) + (if v < k then counts k else 0) := by
    funext k
    by_cases hk : k ≤ v
    · have h₁ : k.val < v.val + 1 := by omega
      have h₂ : ¬ v < k := by omega
      simp [h₁, h₂, perfect k hk]
    · have h₁ : ¬ k.val < v.val + 1 := by omega
      have h₂ : v < k := by omega
      simp [h₁, h₂]
  have h := congrArg total hsplit
  rw [total_add, total_initial, Nat.min_eq_right (by omega)] at h
  rw [h, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt low]
  omega

/-- With a uniform per-threshold error count, the usual exponential bound on
soundness implies the decoding premise by double counting the bad tapes. -/
theorem public_threshold_decode_of_uniform_bound {thresholds tapes noise : Nat}
    (v : Fin thresholds) (counts : Fin thresholds → Nat)
    (perfect : ∀ k, k ≤ v → counts k = tapes)
    (sound : ∀ k, v < k → counts k ≤ noise) (hnoise : thresholds * noise < tapes) :
    total counts / tapes - 1 = v.val := by
  apply public_threshold_decode v counts perfect
  have hb : total (fun k => if v < k then counts k else 0) ≤ thresholds * noise := by
    rw [← total_const noise]
    apply total_le
    intro k
    by_cases hk : v < k
    · simp [hk, sound k hk]
    · simp [hk]
  omega

end NPOracle
