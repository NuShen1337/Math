import Paper.ActivationValue

namespace NPOracle

variable {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}

private theorem rank_prefix_at {k : Nat} {F : Fin (k + 1) → System n}
    {v : Fin (k + 1) → Transcript n} (h₀ : v 0 = zeroTranscript n)
    (ha : Alternates g v) (hc : SystemChain F) (hr : ∀ i, Respects G (F i) ∧ Runs (F i) (v i))
    (j : Fin (k + 1)) : RankAtLeast G g (F j) j.val := by
  let up (i : Fin (j.val + 1)) : Fin (k + 1) := ⟨i.val, by omega⟩
  refine ⟨fun i => F (up i), fun i => v (up i), h₀, ?_, ?_, ?_⟩
  · intro i
    exact ha ⟨i.val, by omega⟩
  · intro a b hab
    exact hc (up a) (up b) hab
  · intro a
    refine ⟨(hr (up a)).1, hc (up a) j ?_, (hr (up a)).2⟩
    have h : a.val < j.val + 1 := a.isLt
    change a.val ≤ j.val
    omega

private theorem rank_splice {k l : Nat} (j : Fin (k + 1))
    {F : Fin (k + 1) → System n} {v : Fin (k + 1) → Transcript n}
    (ha : Alternates g v) (hc : SystemChain F)
    (hf : ∀ i, Respects G (F i) ∧ Below (F i) H ∧ Runs (F i) (v i))
    {E : Fin (l + 1) → System n} {u : Fin (l + 1) → Transcript n}
    (h₀ : u 0 = zeroTranscript n) (hu : Alternates g u) (he : SystemChain E)
    (hevalid : ∀ t, Respects G (E t) ∧ Below (E t) (F j) ∧ Runs (E t) (u t))
    (hjoin : g (u (Fin.last l)) = g (v j)) : RankAtLeast G g H (l + (k - j.val)) := by
  let m := l + (k - j.val)
  let up (t : Fin (m + 1)) (h : t.val ≤ l) : Fin (l + 1) := ⟨t.val, by omega⟩
  let right (t : Fin (m + 1)) (h : l < t.val) : Fin (k + 1) :=
    ⟨j.val + (t.val - l), by dsimp [m] at *; omega⟩
  let seq (t : Fin (m + 1)) : System n :=
    if h : t.val ≤ l then E (up t h) else F (right t (by omega))
  let vec (t : Fin (m + 1)) : Transcript n :=
    if h : t.val ≤ l then u (up t h) else v (right t (by omega))
  have hseqL (t : Fin (m + 1)) (ht : t.val ≤ l) : seq t = E (up t ht) := by simp [seq, ht]
  have hseqR (t : Fin (m + 1)) (ht : l < t.val) : seq t = F (right t ht) := by
    simp [seq, show ¬ t.val ≤ l by omega]
  have hvecL (t : Fin (m + 1)) (ht : t.val ≤ l) : vec t = u (up t ht) := by simp [vec, ht]
  have hvecR (t : Fin (m + 1)) (ht : l < t.val) : vec t = v (right t ht) := by
    simp [vec, show ¬ t.val ≤ l by omega]
  refine ⟨seq, vec, ?_, ?_, ?_, ?_⟩
  · rw [hvecL 0 (Nat.zero_le _)]
    exact h₀
  · intro t
    have ht : t.val < m := t.isLt
    rcases Nat.lt_trichotomy t.val l with hh | hh | hh
    · rw [hvecL t.castSucc (by exact Nat.le_of_lt hh), hvecL t.succ (Nat.succ_le_of_lt hh)]
      exact hu ⟨t.val, hh⟩
    · rw [hvecL t.castSucc (by change t.val ≤ l; omega),
        hvecR t.succ (by change l < t.val + 1; omega)]
      have hLeft : up t.castSucc (by change t.val ≤ l; omega) = Fin.last l := Fin.ext hh
      have hj : j.val < k := by dsimp [m] at ht; omega
      let p : Fin k := ⟨j.val, hj⟩
      have hjcast : p.castSucc = j := Fin.ext rfl
      have hright : right t.succ (by change l < t.val + 1; omega) = p.succ := by
        apply Fin.ext
        change j.val + (t.val + 1 - l) = j.val + 1
        omega
      rw [hLeft, hright, hjoin, ← hjcast]
      exact ha p
    · rw [hvecR t.castSucc hh, hvecR t.succ (by change l < t.val + 1; omega)]
      have hp : j.val + (t.val - l) < k := by dsimp [m] at ht; omega
      let p : Fin k := ⟨j.val + (t.val - l), hp⟩
      have hl : right t.castSucc hh = p.castSucc := Fin.ext rfl
      have hr : right t.succ (by change l < t.val + 1; omega) = p.succ := by
        apply Fin.ext
        change j.val + (t.val + 1 - l) = j.val + (t.val - l) + 1
        omega
      rw [hl, hr]
      exact ha p
  · intro a b hab
    have hab' : a.val ≤ b.val := hab
    by_cases hb : b.val ≤ l
    · have ha' : a.val ≤ l := by omega
      rw [hseqL a ha', hseqL b hb]
      exact he _ _ hab'
    · have hb' : l < b.val := by omega
      rw [hseqR b hb']
      by_cases ha' : a.val ≤ l
      · rw [hseqL a ha']
        intro i p hp
        exact hc j _ (by change j.val ≤ j.val + (b.val - l); omega) i p
          ((hevalid (up a ha')).2.1 i p hp)
      · have ha'' : l < a.val := by omega
        rw [hseqR a ha'']
        exact hc _ _ (by change j.val + (a.val - l) ≤ j.val + (b.val - l); omega)
  · intro t
    by_cases ht : t.val ≤ l
    · rw [hseqL t ht, hvecL t ht]
      obtain ⟨hr, hb, hv⟩ := hevalid (up t ht)
      exact ⟨hr, fun i p hp => (hf j).2.1 i p (hb i p hp), hv⟩
    · have ht' : l < t.val := by omega
      rw [hseqR t ht', hvecR t ht']
      exact hf _

/-- Every rank from zero to the optimum occurs on a single increasing chain below H. -/
theorem rank_levels {k : Nat} (hk : IsRank G g H k) :
    ∃ F : Fin (k + 1) → System n, SystemChain F ∧
      ∀ j, Respects G (F j) ∧ Below (F j) H ∧ IsRank G g (F j) j.val := by
  obtain ⟨F, v, h₀, ha, hc, hf⟩ := hk.1
  refine ⟨F, hc, fun j => ⟨(hf j).1, (hf j).2.1, ?_⟩⟩
  have hpre := rank_prefix_at h₀ ha hc (fun i => ⟨(hf i).1, (hf i).2.2⟩) j
  refine ⟨hpre, ?_⟩
  intro l hl
  obtain ⟨m, hm⟩ := rank_exists G g (F j) (hf j).1
  have hlm := hm.2 l hl
  obtain ⟨E, u, hzero, hu, he, hevalid⟩ := hm.1
  have hre (i : Fin (m + 1)) : g (u i) =
      Bool.xor (g (zeroTranscript n)) (i.val % 2 == 1) := by
    rw [← hzero]
    exact flip_parity hu i
  have hcolor : g (u (Fin.last m)) = g (v j) := by
    rw [hre, ← runs_unique (run_spec (F j)) (hf j).2.2]
    exact (rank_output (hf j).1 hm).symm
  have hsp := rank_splice j ha hc hf hzero hu he hevalid hcolor
  have hbound := hk.2 _ hsp
  omega

end NPOracle
