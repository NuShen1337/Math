import Paper.GraphFamilies
import Paper.FlipCountModel
import Mathlib.Data.Fin.Tuple.Basic

namespace NPOracle

theorem binaryValue_snoc {n : Nat} (x : Transcript n) (p : Bool) :
    binaryValue (Fin.snoc x p) = 2 * binaryValue x + bitValue p := by
  induction n with
  | zero =>
    have h : Fin.snoc (α := fun _ => Bool) x p (0 : Fin 1) = p :=
      Fin.snoc_last (α := fun _ => Bool) p x
    simp [binaryValue, h, bitValue]
  | succ n ih =>
    have htail : (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => Bool) x p i.succ) =
        Fin.snoc (α := fun _ => Bool) (fun i : Fin n => x i.succ) p := by
      funext i
      induction i using Fin.lastCases with
      | last => rw [show (Fin.last n).succ = Fin.last (n + 1) from rfl, Fin.snoc_last, Fin.snoc_last]
      | cast i =>
        change Fin.snoc (α := fun _ => Bool) x p i.succ.castSucc =
          Fin.snoc (α := fun _ => Bool) (fun j : Fin n => x j.succ) p i.castSucc
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    change (if Fin.snoc (α := fun _ => Bool) x p (0 : Fin (n + 2)) then 2 ^ (n + 1) else 0) +
      binaryValue (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => Bool) x p i.succ) =
      2 * ((if x 0 then 2 ^ n else 0) + binaryValue (fun i : Fin n => x i.succ)) + bitValue p
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc, htail, ih,
      Nat.pow_succ]
    cases x 0 <;> simp
    all_goals omega

theorem binaryValue_encode (n k : Nat) : binaryValue (binaryTranscript n k) = k % (2 ^ n) := by
  induction n with
  | zero => simp [binaryValue, Nat.mod_one]
  | succ n ih =>
    simp only [binaryValue, binaryTranscript, Fin.cases_zero, Fin.cases_succ, decide_eq_true_eq, ih]
    let m := 2 ^ n
    have hm : 0 < m := Nat.two_pow_pos _
    have hpow : 2 ^ (n + 1) = m * 2 := Nat.pow_succ ..
    rw [hpow]
    have hmod : (k % (m * 2)) % m = k % m := Nat.mod_mod_of_dvd _ ⟨2, rfl⟩
    rw [← hmod]
    have hl := Nat.mod_lt k (show 0 < m * 2 by omega)
    change (if m ≤ k % (m * 2) then m else 0) + (k % (m * 2)) % m = k % (m * 2)
    by_cases hh : m ≤ k % (m * 2)
    · rw [ite_eq_left hh, Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [ite_eq_right hh, Nat.mod_eq_of_lt (by omega), Nat.zero_add]

theorem binaryValue_injective {n : Nat} {x y : Transcript n}
    (h : binaryValue x = binaryValue y) : x = y := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨i, hi, hp⟩ := first_disagreement hne
  cases hx : x i <;> cases hy : y i
  · exact hi (hx.trans hy.symm)
  · exact (Nat.ne_of_lt (binary_rises hx hy hp)) h
  · exact (Nat.ne_of_lt (binary_rises hy hx hp.symm)) h.symm
  · exact hi (hx.trans hy.symm)

theorem encode_binaryValue {n : Nat} (x : Transcript n) :
    binaryTranscript n (binaryValue x) = x :=
  binaryValue_injective (by rw [binaryValue_encode, Nat.mod_eq_of_lt (binary_bound x)])

theorem binaryValue_zeroTranscript (n : Nat) : binaryValue (zeroTranscript n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binaryValue, zeroTranscript, show binaryValue (fun _ : Fin n => false) = 0 from ih]

theorem binaryTranscript_zero (n : Nat) : binaryTranscript n 0 = zeroTranscript n := by
  apply binaryValue_injective
  rw [binaryValue_encode, binaryValue_zeroTranscript, Nat.zero_mod]

theorem binaryTranscript_last (n k : Nat) :
    binaryTranscript (n + 1) k (Fin.last n) = decide (k % 2 = 1) := by
  induction n with
  | zero =>
    change decide (1 ≤ k % 2) = decide (k % 2 = 1)
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    change binaryTranscript (n + 1) k (Fin.last n) = _
    exact ih

theorem prefixChanges_succ (g : Nat → Bool) (k : Nat) :
    prefixChanges g (k + 1) = prefixChanges g k + (if g k = g (k + 1) then 0 else 1) := by
  simp [prefixChanges, List.range_succ, List.sum_append]

theorem prefixChanges_parity (k : Nat) :
    prefixChanges (fun j => decide (j % 2 = 1)) k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : decide (k % 2 = 1) ≠ decide ((k + 1) % 2 = 1) := by
      intro h
      have hh := decide_eq_decide.mp h
      omega
    rw [prefixChanges_succ, ih, ite_eq_right hn]

@[simp] theorem prefixChanges_zero (g : Nat → Bool) : prefixChanges g 0 = 0 := rfl

theorem prefixChanges_mono (g : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    prefixChanges g a ≤ prefixChanges g b := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    exact he.symm ▸ Nat.le_refl _
  | succ b ih =>
    by_cases he : a = b + 1
    · simp [he]
    · rw [prefixChanges_succ]
      have hb := ih (by omega)
      omega

theorem prefixChanges_rise (g : Nat → Bool) {a b : Nat} (h : a ≤ b) (hne : g a ≠ g b) :
    prefixChanges g a < prefixChanges g b := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    exact False.elim (hne (by rw [he]))
  | succ b ih =>
    have hab : a ≤ b := by
      by_cases he : a = b + 1
      · exact False.elim (hne (by rw [he]))
      · omega
    rw [prefixChanges_succ]
    by_cases he : g b = g (b + 1)
    · simpa [he] using ih hab (fun h' => hne (h'.trans he))
    · have hm := prefixChanges_mono g hab
      simp [he]
      omega

/-- Keep the first index of each new constant run. -/
theorem prefixChanges_subsequence (g : Nat → Bool) (b : Nat) :
    ∃ t : Fin (prefixChanges g b + 1) → Nat,
      t 0 = 0 ∧ (∀ i, t i ≤ b) ∧
      (∀ i j, i < j → t i < t j) ∧
      (∀ i : Fin (prefixChanges g b), g (t i.castSucc) ≠ g (t i.succ)) ∧
      g (t (Fin.last (prefixChanges g b))) = g b := by
  induction b with
  | zero =>
    simp only [prefixChanges_zero]
    refine ⟨fun _ => 0, rfl, fun _ => Nat.le_refl _, ?_, fun i => Fin.elim0 i, rfl⟩
    intro i j hij
    omega
  | succ b ih =>
    obtain ⟨t, h₀, hbound, hinc, hflip, hlast⟩ := ih
    by_cases he : g b = g (b + 1)
    · rw [show prefixChanges g (b + 1) = prefixChanges g b by
        rw [prefixChanges_succ, ite_eq_left he, Nat.add_zero]]
      exact ⟨t, h₀, fun i => Nat.le_trans (hbound i) (Nat.le_succ _), hinc, hflip, hlast.trans he⟩
    · rw [prefixChanges_succ, ite_eq_right he]
      let k := prefixChanges g b
      let u : Fin (k + 2) → Nat := Fin.lastCases (b + 1) t
      have hcast (i : Fin (k + 1)) : u i.castSucc = t i := Fin.lastCases_castSucc i
      have hu : u (Fin.last (k + 1)) = b + 1 := Fin.lastCases_last
      refine ⟨u, ?_, ?_, ?_, ?_, congrArg g hu⟩
      · change u ((0 : Fin (k + 1)).castSucc) = 0
        rw [hcast, h₀]
      · intro i
        induction i using Fin.lastCases with
        | last => exact hu.symm ▸ Nat.le_refl _
        | cast i => rw [hcast]; have := hbound i; omega
      · intro i j hij
        induction i using Fin.lastCases with
        | last =>
          have hj : k + 1 < j.val := hij
          exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ j.isLt) hj)
        | cast i =>
          rw [hcast]
          induction j using Fin.lastCases with
          | last => rw [hu]; have := hbound i; omega
          | cast j => rw [hcast]; exact hinc i j hij
      · intro i
        induction i using Fin.lastCases with
        | last =>
          change g (u (Fin.last k).castSucc) ≠ g (u (Fin.last (k + 1)))
          rw [hcast, hu, hlast]
          exact he
        | cast i =>
          change g (u i.castSucc.castSucc) ≠ g (u i.succ.castSucc)
          simpa only [hcast] using hflip i

theorem complete_negative_change_count (n : Nat) (g : Transcript n → Bool) :
    IsRank (CompleteNegative n) g (topSystem n)
      (prefixChanges (fun k => g (binaryTranscript n k)) (2 ^ n - 1)) := by
  let M := 2 ^ n - 1
  let word := fun k => g (binaryTranscript n k)
  have htop : Respects (CompleteNegative n) (topSystem n) := fun _ _ _ _ _ => trivial
  constructor
  · obtain ⟨t, h₀, hbound, hinc, hflip, _⟩ := prefixChanges_subsequence word M
    apply (rank_certificate _ g _ htop _).mpr
    refine ⟨fun i => binaryTranscript n (t i), ?_, hflip, ?_, fun _ _ _ _ => trivial⟩
    · change binaryTranscript n (t 0) = zeroTranscript n
      rw [h₀, binaryTranscript_zero]
    intro i j hij
    apply (complete_negative_compatible _ _).mpr
    have hi := hbound i
    have hj := hbound j
    have hp := Nat.two_pow_pos n
    rw [binaryValue_encode, binaryValue_encode, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    exact Nat.le_of_lt (hinc i j hij)
  · intro k hk
    obtain ⟨v, _, ha, hc, _⟩ := (rank_certificate _ _ _ htop k).mp hk
    have hle : ∀ i, i.val ≤ prefixChanges word (binaryValue (v i)) := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have hij : i.castSucc < i.succ := Nat.lt_succ_self _
        have hbin := (complete_negative_compatible _ _).mp (hc _ _ hij)
        have hdiff : word (binaryValue (v i.castSucc)) ≠ word (binaryValue (v i.succ)) := by
          simpa only [word, encode_binaryValue] using ha i
        have hg := prefixChanges_rise word hbin hdiff
        exact Nat.le_trans (Nat.succ_le_succ ih) hg
    exact Nat.le_trans (hle (Fin.last k)) (prefixChanges_mono word (by
      have := binary_bound (v (Fin.last k))
      omega))

theorem prefixChanges_congr {g h : Nat → Bool} {m : Nat}
    (he : ∀ i, i ≤ m → g i = h i) : prefixChanges g m = prefixChanges h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixChanges_succ, prefixChanges_succ, ih (fun i hi => he i (by omega)),
      he m (by omega), he (m + 1) (Nat.le_refl _)]

private def separatedWord (f : Nat → Bool) (k : Nat) : Bool :=
  f (k / 4) && (k % 4 == 1)

private theorem separatedWord_zero (f : Nat → Bool) (b : Nat) :
    separatedWord f (4 * b) = false := by
  have hm : (4 * b) % 4 = 0 := by omega
  simp [separatedWord, hm]

private theorem separatedWord_one (f : Nat → Bool) (b : Nat) :
    separatedWord f (4 * b + 1) = f b := by
  have hd : (4 * b + 1) / 4 = b := by omega
  have hm : (4 * b + 1) % 4 = 1 := by omega
  simp [separatedWord, hd, hm]

private theorem separatedWord_two (f : Nat → Bool) (b : Nat) :
    separatedWord f (4 * b + 2) = false := by
  have hm : (4 * b + 2) % 4 = 2 := by omega
  simp [separatedWord, hm]

private theorem separatedWord_three (f : Nat → Bool) (b : Nat) :
    separatedWord f (4 * b + 3) = false := by
  have hm : (4 * b + 3) % 4 = 3 := by omega
  simp [separatedWord, hm]

private theorem separatedWord_count (f : Nat → Bool) (b : Nat) :
    prefixChanges (separatedWord f) (4 * b) =
      2 * ((List.range b).map (fun k => if f k then 1 else 0)).sum := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hs : 4 * (b + 1) = 4 * b + 4 := by omega
    have hz := separatedWord_zero f (b + 1)
    rw [hs] at hz
    rw [hs, List.range_succ]
    change prefixChanges (separatedWord f) ((((4 * b + 1) + 1) + 1) + 1) = _
    rw [prefixChanges_succ, prefixChanges_succ, prefixChanges_succ, prefixChanges_succ, ih]
    rw [hz, separatedWord_three, separatedWord_two, separatedWord_one, separatedWord_zero]
    cases hf : f b <;> simp [hf, List.sum_append, Nat.mul_add]

theorem counting_gadget_rank (n : Nat) (g : Transcript n → Bool) :
    IsRank (CompleteNegative (n + 2)) (countGadget g) (topSystem (n + 2))
      (2 * acceptingAssignments g) := by
  let f := fun k => g (binaryTranscript n k)
  let m := 2 ^ (n + 2)
  have hm : m = 4 * 2 ^ n := by
    change 2 ^ (n + 2) = _
    rw [Nat.pow_add]
    simp [Nat.mul_comm]
  have hmp : 0 < m := Nat.two_pow_pos _
  have hlast : m - 1 + 1 = m := by omega
  have hfinal : separatedWord f (m - 1) = separatedWord f m := by
    have he : m - 1 = 4 * (2 ^ n - 1) + 3 := by omega
    rw [he, hm, separatedWord_three, separatedWord_zero]
  have ha := prefixChanges_succ (separatedWord f) (m - 1)
  rw [hlast, ite_eq_left hfinal, Nat.add_zero] at ha
  have hcount : prefixChanges (fun k => countGadget g (binaryTranscript (n + 2) k)) (m - 1) =
      2 * acceptingAssignments g := by
    rw [prefixChanges_congr (h := separatedWord f) (fun i hi => ?_), ← ha, hm, separatedWord_count]
    · rfl
    · unfold countGadget separatedWord f
      rw [binaryValue_encode, Nat.mod_eq_of_lt (show i < m by omega)]
  have h := complete_negative_change_count (n + 2) (countGadget g)
  change IsRank _ _ _ (prefixChanges _ (m - 1)) at h
  rw [hcount] at h
  exact h

end NPOracle
