import Paper.Alternation

namespace NPOracle

variable {n : Nat} {G : SignedDAG n} {g : Transcript n → Bool} {H : System n}

theorem rank_prefix {j k : Nat} (hjk : j ≤ k) (hH : Respects G H)
    (h : RankAtLeast G g H k) : RankAtLeast G g H j := by
  obtain ⟨v, h₀, ha, hc, hv⟩ := (rank_certificate G g H hH k).mp h
  let lift : Fin (j + 1) → Fin (k + 1) := fun i => ⟨i.val, by omega⟩
  have hlift₀ : lift 0 = 0 := Fin.ext rfl
  apply (rank_certificate G g H hH j).mpr
  refine ⟨v ∘ lift, ?_, ?_, ?_, fun i => hv (lift i)⟩
  · change v (lift 0) = zeroTranscript n
    rw [hlift₀, h₀]
  · intro i
    exact ha ⟨i.val, by omega⟩
  · intro a b hab
    exact hc (lift a) (lift b) hab

theorem even_threshold_blocks (hH : Respects G H) (s : Nat) :
    RankAtLeast G g H (2 * s) ↔ IndependentBlocks G g H s := by
  constructor
  · intro hr
    obtain ⟨v, h₀, ha, hc, hv⟩ := (rank_certificate G g H hH _).mp hr
    let position (i : Fin s) (t : Bool) : Fin (2 * s + 1) :=
      ⟨2 * i.val + (if t then 2 else 1), by split <;> omega⟩
    have ho : ∀ i, g (v (position i false)) ≠ g (zeroTranscript n) := by
      intro i
      have he := flip_parity ha (position i false)
      rw [h₀] at he
      have hp : (position i false).val % 2 = 1 := by change (2 * i.val + 1) % 2 = 1; omega
      rw [hp] at he
      cases hb : g (zeroTranscript n) <;> simp_all
    have he : ∀ i, g (v (position i true)) = g (zeroTranscript n) := by
      intro i
      have he := flip_parity ha (position i true)
      rw [h₀] at he
      have hp : (position i true).val % 2 = 0 := by change (2 * i.val + 2) % 2 = 0; omega
      simpa [hp] using he
    have hlt : ∀ i, position i false < position i true := by
      intro i
      change 2 * i.val + 1 < 2 * i.val + 2
      omega
    refine ⟨fun i t => v (position i t), ?_, ?_⟩
    · intro i
      have h := hc _ _ (hlt i)
      refine ⟨compatible_binary_lt h ?_, h, ho i, he i, fun t => hv _⟩
      intro ht
      exact ho i ((congrArg g ht).trans (he i))
    · intro i j hij
      have hp : ∀ x y, position i x < position j y := by
        intro x y
        have hij' : i.val < j.val := hij
        change 2 * i.val + (if x then 2 else 1) < 2 * j.val + (if y then 2 else 1)
        cases x <;> cases y <;> simp <;> omega
      exact ⟨compatible_binary_lt (hc _ _ (hp true false))
        (fun ht => ho j ((congrArg g ht).symm.trans (he i))),
        fun x y => hc _ _ (hp x y)⟩
  · rintro ⟨b, hb, hbefore⟩
    let slot (j : Fin (2 * s + 1)) (h : 0 < j.val) : Fin s :=
      ⟨(j.val - 1) / 2, by omega⟩
    let v (j : Fin (2 * s + 1)) :=
      if h : 0 < j.val then b (slot j h) (j.val % 2 == 0) else zeroTranscript n
    have hzero : v 0 = zeroTranscript n := by simp [v]
    have hz (j : Fin (2 * s + 1)) (h : j.val = 0) : v j = zeroTranscript n := by
      simp [v, h]
    have hp (j : Fin (2 * s + 1)) (h : 0 < j.val) :
        v j = b (slot j h) (j.val % 2 == 0) := by simp [v, h]
    have hpar (j : Fin (2 * s + 1)) :
        g (v j) = Bool.xor (g (zeroTranscript n)) (j.val % 2 == 1) := by
      by_cases hj : 0 < j.val
      · rw [hp j hj]
        by_cases hm : j.val % 2 = 0
        · simp [hm, (hb (slot j hj)).2.2.2.1]
        · have hm' : j.val % 2 = 1 := by omega
          have ht := (hb (slot j hj)).2.2.1
          rw [hm']
          simp
          generalize h₀ : g (zeroTranscript n) = z at ht ⊢
          cases z <;> cases hval : g (b (slot j hj) false) <;> simp_all
      · have h : j.val = 0 := by omega
        simp [hz j h, h]
    apply (rank_certificate G g H hH _).mpr
    refine ⟨v, hzero, ?_, ?_, ?_⟩
    · intro j
      rw [hpar j.castSucc, hpar j.succ]
      change Bool.xor _ (j.val % 2 == 1) ≠ Bool.xor _ ((j.val + 1) % 2 == 1)
      by_cases hm : j.val % 2 = 0
      · have hs : (j.val + 1) % 2 = 1 := by omega
        cases g (zeroTranscript n) <;> simp [hm, hs]
      · have hm' : j.val % 2 = 1 := by omega
        have hs : (j.val + 1) % 2 = 0 := by omega
        cases g (zeroTranscript n) <;> simp [hm', hs]
    · intro i j hij
      have hij' : i.val < j.val := hij
      by_cases hi : 0 < i.val
      · have hj : 0 < j.val := by omega
        rw [hp i hi, hp j hj]
        by_cases hs : slot i hi < slot j hj
        · exact (hbefore _ _ hs).2 _ _
        · have hn : ¬ (i.val - 1) / 2 < (j.val - 1) / 2 := hs
          have hsame : slot i hi = slot j hj := Fin.ext (by dsimp [slot]; omega)
          have hm : i.val % 2 = 1 := by omega
          have hm' : j.val % 2 = 0 := by omega
          simp [hsame, hm, hm']
          exact (hb (slot j hj)).2.1
      · have h : i.val = 0 := by omega
        rw [hz i h]
        intro l hl
        simp [zeroTranscript] at hl
    · intro j
      by_cases hj : 0 < j.val
      · rw [hp j hj]
        exact (hb _).2.2.2.2 _
      · have h : j.val = 0 := by omega
        rw [hz j h]
        intro i _ hi
        simp [zeroTranscript] at hi

theorem block_number_exact (hH : Respects G H) {k : Nat} (hr : IsRank G g H k) :
    ∃ s, IsIndependenceNumber G g H s ∧
      k = 2 * s + (if g (zeroTranscript n) = g (run H) then 0 else 1) := by
  refine ⟨k / 2, ⟨(even_threshold_blocks hH _).mp (rank_prefix (by omega) hH hr.1), ?_⟩, ?_⟩
  · intro l hl
    have h := hr.2 (2 * l) ((even_threshold_blocks hH l).mpr hl)
    omega
  · rw [rank_output hH hr]
    by_cases hm : k % 2 = 0
    · simp [hm]
      omega
    · have ho : k % 2 = 1 := by omega
      cases g (zeroTranscript n) <;> simp [ho] <;> omega

end NPOracle
