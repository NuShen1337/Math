import Paper.Activation
import Theoretical.Machines.Core.FiniteMaximum

namespace NPOracle

variable {n k : Nat} {G : SignedDAG n}

theorem rank_certificate (G : SignedDAG n) (g : Transcript n → Bool) (H : System n)
    (hH : Respects G H) (k : Nat) :
    RankAtLeast G g H k ↔
      ∃ v : Fin (k + 1) → Transcript n, v 0 = zeroTranscript n ∧ Alternates g v ∧
        TranscriptChain G v ∧ ∀ a, Certified H (v a) := by
  constructor
  · rintro ⟨F, v, h₀, ha, hchain, hf⟩
    exact ⟨v, h₀, ha, (chain_iff G H hH).mp ⟨F, hchain, hf⟩⟩
  · rintro ⟨v, h₀, ha, hchain, hf⟩
    obtain ⟨F, hF, hr⟩ := (chain_iff G H hH).mpr ⟨hchain, hf⟩
    exact ⟨F, v, h₀, ha, hF, hr⟩

theorem compatible_binary_lt {x y : Transcript n} (h : Compatible G x y) (he : x ≠ y) :
    binaryValue x < binaryValue y := by
  obtain ⟨i, hn, hp⟩ := first_disagreement he
  have hx : x i = false := by
    cases ht : x i
    · rfl
    · exact False.elim (hn (ht.trans (h i ht (hp ▸ localLE_refl _ _)).symm))
  have hy : y i = true := by
    cases ht : y i
    · exact False.elim (hn (hx.trans ht.symm))
    · rfl
  exact binary_rises hx hy hp

theorem flip_parity {g : Transcript n → Bool} {v : Fin (k + 1) → Transcript n}
    (h : Alternates g v) : ∀ j, g (v j) = Bool.xor (g (v 0)) (j.val % 2 == 1) := by
  intro j
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hh := h j
    rw [ih] at hh
    have hp : (j.succ.val % 2 == 1) = !(j.castSucc.val % 2 == 1) := by
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [hp]
    generalize h₀ : g (v 0) = b at hh ⊢
    generalize hm : (j.castSucc.val % 2 == 1) = c at hh ⊢
    generalize hs : g (v j.succ) = d at hh ⊢
    cases b <;> cases c <;> cases d <;> simp_all

theorem rank_bound {g : Transcript n → Bool} {H : System n} (hH : Respects G H)
    (h : RankAtLeast G g H k) : k < 2 ^ n := by
  obtain ⟨v, _, ha, hc, _⟩ := (rank_certificate G g H hH k).mp h
  have hle : ∀ j, j.val ≤ binaryValue (v j) := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have ht := compatible_binary_lt (hc j.castSucc j.succ (by change j.val < j.val + 1; omega))
        (fun he => ha j (congrArg g he))
      have hj : j.succ.val = j.castSucc.val + 1 := rfl
      omega
  have ht := hle (Fin.last k)
  have hb := binary_bound (v (Fin.last k))
  exact Nat.lt_of_le_of_lt ht hb

theorem rank_exists (G : SignedDAG n) (g : Transcript n → Bool) (H : System n)
    (hH : Respects G H) : ∃ k, IsRank G g H k := by
  have h₀ : RankAtLeast G g H 0 := by
    apply (rank_certificate G g H hH 0).mpr
    refine ⟨fun _ => zeroTranscript n, rfl, fun j => Fin.elim0 j, ?_, ?_⟩
    · intro a b h
      omega
    · intro _ i _ hi
      simp [zeroTranscript] at hi
  obtain ⟨k, hk, _, hmax⟩ := largestBelow (RankAtLeast G g H) (2 ^ n) 0 (Nat.zero_le _) h₀
  exact ⟨k, hk, fun l hl => hmax l hl (Nat.le_of_lt (rank_bound hH hl))⟩

private theorem output_of_last {g : Transcript n → Bool} {H : System n}
    (hH : Respects G H) (hr : IsRank G g H k) {v : Fin (k + 1) → Transcript n}
    (h₀ : v 0 = zeroTranscript n) (ha : Alternates g v) (hc : TranscriptChain G v)
    (hv : ∀ a, Certified H (v a)) : g (v (Fin.last k)) = g (run H) := by
  apply Classical.byContradiction
  intro he
  let w : Fin (k + 2) → Transcript n := Fin.lastCases (run H) v
  have hw₀ : w 0 = zeroTranscript n := by
    change w ((0 : Fin (k + 1)).castSucc) = zeroTranscript n
    simpa only [w, Fin.lastCases_castSucc] using h₀
  have hwa : Alternates g w := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      change g (w (Fin.last k).castSucc) ≠ g (w (Fin.last (k + 1)))
      simpa [w] using he
    | cast j =>
      change g (w j.castSucc.castSucc) ≠ g (w j.succ.castSucc)
      simpa only [w, Fin.lastCases_castSucc] using ha j
  have hwc : TranscriptChain G w := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      have hl : k + 1 < b.val := hab
      omega
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last]
        intro i hi hp
        exact ((run_spec H) i).mpr (hH i _ _ hp (hv a i i.isLt hi))
      | cast b =>
        have hl : a.val < b.val := hab
        simpa only [w, Fin.lastCases_castSucc] using hc a b hl
  have hwv : ∀ a, Certified H (w a) := by
    intro a
    induction a using Fin.lastCases with
    | last => simpa [w] using runs_certified (run_spec H)
    | cast a => simpa [w] using hv a
  exact Nat.not_succ_le_self _ (hr.2 _ ((rank_certificate G g H hH (k + 1)).mpr
    ⟨w, hw₀, hwa, hwc, hwv⟩))

theorem rank_output {g : Transcript n → Bool} {H : System n}
    (hH : Respects G H) (hr : IsRank G g H k) :
    g (run H) = Bool.xor (g (zeroTranscript n)) (k % 2 == 1) := by
  obtain ⟨v, h₀, ha, hc, hv⟩ := (rank_certificate G g H hH k).mp hr.1
  have hp := flip_parity ha (Fin.last k)
  rw [h₀, output_of_last hH hr h₀ ha hc hv] at hp
  exact hp

theorem rank_monotone {g : Transcript n → Bool} {F H : System n} (h : Below F H)
    (hk : RankAtLeast G g F k) : RankAtLeast G g H k := by
  obtain ⟨C, v, h₀, ha, hchain, hf⟩ := hk
  refine ⟨C, v, h₀, ha, hchain, fun j => ?_⟩
  exact ⟨(hf j).1, fun i p hi => h i p ((hf j).2.1 i p hi), (hf j).2.2⟩

theorem equivalent_certificates_rank {g : Transcript n → Bool} {F H : System n}
    (hF : Respects G F) (hH : Respects G H) (he : SameCertificates F H) :
    RankAtLeast G g F k ↔ RankAtLeast G g H k := by
  rw [rank_certificate G g F hF, rank_certificate G g H hH]
  constructor
  · rintro ⟨v, h₀, ha, hc, hv⟩
    exact ⟨v, h₀, ha, hc, fun i => (he (v i)).mp (hv i)⟩
  · rintro ⟨v, h₀, ha, hc, hv⟩
    exact ⟨v, h₀, ha, hc, fun i => (he (v i)).mpr (hv i)⟩

end NPOracle
