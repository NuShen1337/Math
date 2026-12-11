import Theoretical.Semantic.SemanticGraphE6Model
import Theoretical.Semantic.SemanticGraphE2
import Theoretical.Semantic.SemanticGraphE5
import Paper.CompleteNegative
import Theoretical.Hierarchy.Toda.TodaRewire
import Theoretical.Hierarchy.Toda.TodaEmit

/-! E6: `Σ₃ᴾ`-completeness of unconstrained minimum certificate-preserving graph
decision `MinCertGraph` (and `Σ₃ᴾ` membership of its prefix-extension language
`MinCertGraphPrefix`), using the tag-parity forcing gadget from `SemanticGraphE6Model`. -/

namespace NPOracle.SemanticGraph

open Polynomial ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate
open BitEmit AdaptiveSATBlocks TodaExistential.Timed TodaExistential.Emit CertificateVerifier

/-! ### 1. `encodeNat` canonical characterization and `decodeMinCertQuery` -/

theorem isValidMinCertQuery_tests {A : Type} {s code : A → List Bool} (hc : Writes s code) :
    Tests s (fun a => (decodeMinCertQuery (code a)).isSome) := by
  let len := fun a => (indexOnes.apply false (code a)).length
  let r0 := fun a => (code a).drop (len a + 1)
  have hu := hasUnary_tests hc
  have hlen : Counts s len := hc.ones
  have hr0 : Writes s r0 := hc.drop (hlen.add (Counts.constant s 1))
  have hfit := hlen.le hr0.length
  have hf := isValidRawSystem_tests (hr0.take hlen)
  refine (hu.and (hfit.and hf)).same fun a => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, decodeMinCertQuery, bind]
  cases hr : readUnary (code a) with
  | none => simp
  | some p =>
    obtain ⟨l, r⟩ := p
    obtain ⟨hl, hr'⟩ := readUnary_some_vals hr
    have hl' : len a = l := hl
    have hr'' : r0 a = r := by dsimp [r0]; rw [hl', hr']
    simp only [Option.isSome_some, true_and, Option.bind_some, hl', hr'']
    split_ifs with hle
    · cases RawSystem.decode (r.take l) <;> simp [hle]
    · simp [hle]

theorem decodeMinCertQuery_spec {bits : List Bool} {F : RawSystem} {K : Nat}
    (h : decodeMinCertQuery bits = some (F, K)) :
    ∃ kBits : List Bool, bits = frame F.encode kBits ∧ K = readNat kBits ∧
      F.q ≤ bits.length ∧ F.witnessBits ≤ bits.length := by
  unfold decodeMinCertQuery at h
  simp only [bind] at h
  cases hu : readUnary bits with
  | none => rw [hu] at h; cases h
  | some p =>
    obtain ⟨l, r0⟩ := p
    rw [hu, Option.bind_some] at h
    split_ifs at h with hle
    · cases hF : RawSystem.decode (r0.take l) with
      | none => rw [hF] at h; cases h
      | some F' =>
        rw [hF, Option.bind_some] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hFe := rawSystem_decode_exact hF
        have hl : l = F'.encode.length := by rw [← hFe, List.length_take, min_eq_left hle]
        have hbits : bits = frame F'.encode (r0.drop l) := by
          rw [readUnary_prefix hu, frame, List.append_assoc, ← hl, ← hFe, List.take_append_drop]
        have hfl : F'.encode.length ≤ bits.length := by rw [hbits, frame]; simp; omega
        exact ⟨r0.drop l, hbits, rfl, (rawSystem_q_le_len F').trans hfl, (rawSystem_w_le_len F').trans hfl⟩

theorem encodeNat_headD (K : Nat) : (encodeNat K).headD true = true := by
  cases hK : K with
  | zero => simp [encodeNat]
  | succ m =>
    have hpos : 0 < (m + 1).size := Nat.size_pos.mpr (Nat.succ_pos m)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    unfold encodeNat
    rw [hd, List.ofFn_succ, List.headD_cons]
    simp only [binaryTranscript, Fin.cases_zero, decide_eq_true_eq]
    have hlt : m + 1 < 2 ^ (d + 1) := by have := Nat.lt_size_self (m + 1); rwa [hd] at this
    rw [Nat.mod_eq_of_lt hlt]
    by_contra h
    have := Nat.size_le.mpr (Nat.lt_of_not_ge h)
    omega

theorem encodeNat_canonical (kBits : List Bool) (h : kBits.headD true = true) :
    encodeNat (readNat kBits) = kBits := by
  cases kBits with
  | nil => simp [readNat, binaryValue, encodeNat]
  | cons b rest =>
    simp only [List.headD_cons] at h
    subst h
    have hrv : readNat (true :: rest) = 2 ^ rest.length + binaryValue (fun j : Fin rest.length => rest.get j) := by
      unfold readNat
      change binaryValue (fun i : Fin (rest.length + 1) => (true :: rest).get i) = _
      simp [binaryValue]
    have hlt := binary_bound (fun j : Fin rest.length => rest.get j)
    have hsz : (readNat (true :: rest)).size = rest.length + 1 := by
      apply le_antisymm
      · exact Nat.size_le.mpr (by rw [hrv, Nat.pow_succ]; omega)
      · by_contra hle
        have := Nat.lt_size_self (readNat (true :: rest))
        have hp : 2 ^ (readNat (true :: rest)).size ≤ 2 ^ rest.length :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have haux : ∀ (m : Nat) (v : Transcript m) (s : Nat) (hs : s = m),
        List.ofFn (binaryTranscript s (binaryValue v)) = List.ofFn v := by
      rintro m v _ rfl; rw [encode_binaryValue]
    unfold encodeNat readNat at hsz ⊢
    exact (haux (true :: rest).length (true :: rest).get _ hsz).trans (List.ofFn_get (true :: rest))

/-! ### 2. `Σ₃ᴾ` membership of `MinCertGraph` and `MinCertGraphPrefix` -/

private noncomputable def rvStepOkAt (n : Nat) (F : RawSystem) (hq : F.q ≤ n) (hw : F.witnessBits ≤ n)
    (gBits : List Bool) (b : Transcript (n + (n + (n + (n * n + (n * n + n))))))
    (c : Transcript n) (iv : Nat) : Bool :=
  let G := ThresholdEncoding.readSigns F.q gBits
  if hi : iv < F.q then
    let i : Fin F.q := ⟨iv, hi⟩
    let p : History i := fun k => b ⟨n + k.val, by have := k.isLt; omega⟩
    let q' : History i := fun k => b ⟨2 * n + k.val, by have := k.isLt; omega⟩
    let α : Transcript (F.q * F.witnessBits) := fun k =>
      b ⟨3 * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩
    let β : Transcript (F.q * F.witnessBits) := fun k =>
      b ⟨3 * n + n * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩
    let w1 : Transcript F.witnessBits := fun k =>
      b ⟨3 * n + 2 * (n * n) + k.val, by have := k.isLt; omega⟩
    let w0 : Transcript F.witnessBits := fun k => c ⟨k.val, by have := k.isLt; omega⟩
    !(decide (∀ j : Fin i.val, p j = true →
        (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
          (Fin.append (fun k : Fin j.val => p ⟨k.val, k.isLt.trans j.isLt⟩)
            (AdaptiveSATBlocks.readTable α ⟨j.val, j.isLt.trans i.isLt⟩)) = true) &&
      decide (∀ j : Fin i.val, q' j = true →
        (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
          (Fin.append (fun k : Fin j.val => q' ⟨k.val, k.isLt.trans j.isLt⟩)
            (AdaptiveSATBlocks.readTable β ⟨j.val, j.isLt.trans i.isLt⟩)) = true) &&
      @decide (LocalLE G.graph i p q') (Classical.propDecidable _) &&
      (F.verify i).eval (Fin.append p w1) &&
      !((F.verify i).eval (Fin.append q' w0)))
  else true

private noncomputable def rvStepOk (n : Nat) (F : RawSystem) (hq : F.q ≤ n) (hw : F.witnessBits ≤ n)
    (gBits : List Bool) (b : Transcript (n + (n + (n + (n * n + (n * n + n))))))
    (c : Transcript n) : Bool :=
  rvStepOkAt n F hq hw gBits b c (indexOnes.apply false ((List.ofFn b).take n)).length

private theorem rvStepOk_iff {n : Nat} {F : RawSystem} (hq : F.q ≤ n) (hw : F.witnessBits ≤ n)
    (gBits : List Bool) :
    (∀ b, ∃ c, rvStepOk n F hq hw gBits b c = true) ↔
      RelativeValid (ThresholdEncoding.readSigns F.q gBits).graph F.system := by
  let G := ThresholdEncoding.readSigns F.q gBits
  have hqm := Nat.mul_le_mul hq hw
  constructor
  · intro hall i xt yt hxt hyt hle ⟨w1, hw1⟩
    let p := history xt i
    let q' := history yt i
    obtain ⟨α, hα⟩ := (certifiedBefore_witness_iff F i p).mp ⟨xt, hxt, rfl⟩
    obtain ⟨β, hβ⟩ := (certifiedBefore_witness_iff F i q').mp ⟨yt, hyt, rfl⟩
    let b : Transcript (n + (n + (n + (n * n + (n * n + n))))) := fun s =>
      if hs0 : s.val < i.val then true
      else if hs1 : n ≤ s.val ∧ s.val - n < i.val then p ⟨s.val - n, hs1.2⟩
      else if hs2 : 2 * n ≤ s.val ∧ s.val - 2 * n < i.val then q' ⟨s.val - 2 * n, hs2.2⟩
      else if hs3 : 3 * n ≤ s.val ∧ s.val - 3 * n < F.q * F.witnessBits then α ⟨s.val - 3 * n, hs3.2⟩
      else if hs4 : 3 * n + n * n ≤ s.val ∧ s.val - (3 * n + n * n) < F.q * F.witnessBits then
        β ⟨s.val - (3 * n + n * n), hs4.2⟩
      else if hs5 : 3 * n + 2 * (n * n) ≤ s.val ∧ s.val - (3 * n + 2 * (n * n)) < F.witnessBits then
        w1 ⟨s.val - (3 * n + 2 * (n * n)), hs5.2⟩
      else false
    have htake : (List.ofFn b).take n = List.replicate i.val true ++ false :: List.replicate (n - i.val - 1) false := by
      apply List.ext_getElem
      · simp; have := i.isLt; omega
      · intro s hs1 _
        have hslt : s < n := by simp at hs1; omega
        rw [List.getElem_take, List.getElem_ofFn]
        by_cases hsi : s < i.val
        · simp [b, hsi, List.getElem_append_left]
        · rw [List.getElem_append_right (by simp; omega)]
          have hbF : b ⟨s, by omega⟩ = false := by
            simp only [b, hsi, ↓reduceDIte, show ¬ (n ≤ s ∧ s - n < i.val) by omega,
              show ¬ (2 * n ≤ s ∧ s - 2 * n < i.val) by omega,
              show ¬ (3 * n ≤ s ∧ s - 3 * n < F.q * F.witnessBits) by omega,
              show ¬ (3 * n + n * n ≤ s ∧ s - (3 * n + n * n) < F.q * F.witnessBits) by omega,
              show ¬ (3 * n + 2 * (n * n) ≤ s ∧ s - (3 * n + 2 * (n * n)) < F.witnessBits) by omega]
          rw [hbF]; simp only [List.length_replicate]
          have hfls : ∀ (k : Nat) (hk : k < (false :: List.replicate (n - i.val - 1) false).length),
              (false :: List.replicate (n - i.val - 1) false)[k] = false := fun k hk => by cases k <;> simp
          exact (hfls _ _).symm
    have hones : (indexOnes.apply false ((List.ofFn b).take n)).length = i.val := by
      rw [htake, show List.replicate i.val true ++ false :: List.replicate (n - i.val - 1) false =
          unary i.val ++ List.replicate (n - i.val - 1) false by simp [unary, List.append_assoc],
        first_ones, List.length_replicate]
    by_contra hno
    obtain ⟨c0, hc0⟩ := hall b
    have hpE : (fun k : Fin i.val => b ⟨n + k.val, by omega⟩) = p := funext fun k => by
      simp [b, show ¬ n + k.val < i.val by have := i.isLt; omega, k.isLt]
    have hqE : (fun k : Fin i.val => b ⟨2 * n + k.val, by omega⟩) = q' := funext fun k => by
      simp [b, show ¬ 2 * n + k.val < i.val by have := i.isLt; omega,
        show ¬ (n ≤ 2 * n + k.val ∧ 2 * n + k.val - n < i.val) by have := i.isLt; omega, k.isLt]
    have hαE : (fun k : Fin (F.q * F.witnessBits) => b ⟨3 * n + k.val, by omega⟩) = α := funext fun k => by
      simp [b, show ¬ 3 * n + k.val < i.val by have := i.isLt; omega,
        show ¬ (n ≤ 3 * n + k.val ∧ 3 * n + k.val - n < i.val) by have := i.isLt; omega,
        show ¬ (2 * n ≤ 3 * n + k.val ∧ 3 * n + k.val - 2 * n < i.val) by have := i.isLt; omega, k.isLt]
    have hβE : (fun k : Fin (F.q * F.witnessBits) => b ⟨3 * n + n * n + k.val, by omega⟩) = β := funext fun k => by
      simp [b, show ¬ 3 * n + n * n + k.val < i.val by have := i.isLt; omega,
        show ¬ (n ≤ 3 * n + n * n + k.val ∧ 3 * n + n * n + k.val - n < i.val) by have := i.isLt; omega,
        show ¬ (2 * n ≤ 3 * n + n * n + k.val ∧ 3 * n + n * n + k.val - 2 * n < i.val) by have := i.isLt; omega,
        show ¬ (3 * n ≤ 3 * n + n * n + k.val ∧ 3 * n + n * n + k.val - 3 * n < F.q * F.witnessBits) by omega, k.isLt]
    have hw1E : (fun k : Fin F.witnessBits => b ⟨3 * n + 2 * (n * n) + k.val, by omega⟩) = w1 := funext fun k => by
      simp [b, show ¬ 3 * n + 2 * (n * n) + k.val < i.val by have := i.isLt; omega,
        show ¬ (n ≤ 3 * n + 2 * (n * n) + k.val ∧ 3 * n + 2 * (n * n) + k.val - n < i.val) by have := i.isLt; omega,
        show ¬ (2 * n ≤ 3 * n + 2 * (n * n) + k.val ∧ 3 * n + 2 * (n * n) + k.val - 2 * n < i.val) by have := i.isLt; omega,
        show ¬ (3 * n ≤ 3 * n + 2 * (n * n) + k.val ∧ 3 * n + 2 * (n * n) + k.val - 3 * n < F.q * F.witnessBits) by omega,
        show ¬ (3 * n + n * n ≤ 3 * n + 2 * (n * n) + k.val ∧ 3 * n + 2 * (n * n) + k.val - (3 * n + n * n) < F.q * F.witnessBits) by omega, k.isLt]
    rw [rvStepOk, hones, rvStepOkAt] at hc0
    simp only [i.isLt, ↓reduceDIte, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Bool.not_eq_false'] at hc0
    have hgoal : ∀ (p' q'' : History i) (α' β' : Transcript (F.q * F.witnessBits)) (w1' : Transcript F.witnessBits),
        p' = p → q'' = q' → α' = α → β' = β → w1' = w1 →
        (∀ j : Fin i.val, p' j = true →
          (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
            (Fin.append (fun k : Fin j.val => p' ⟨k.val, k.isLt.trans j.isLt⟩)
              (AdaptiveSATBlocks.readTable α' ⟨j.val, j.isLt.trans i.isLt⟩)) = true) ∧
        (∀ j : Fin i.val, q'' j = true →
          (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
            (Fin.append (fun k : Fin j.val => q'' ⟨k.val, k.isLt.trans j.isLt⟩)
              (AdaptiveSATBlocks.readTable β' ⟨j.val, j.isLt.trans i.isLt⟩)) = true) ∧
        LocalLE G.graph i p' q'' ∧ (F.verify i).eval (Fin.append p' w1') = true := by
      rintro _ _ _ _ _ rfl rfl rfl rfl rfl; exact ⟨hα, hβ, hle, hw1⟩
    obtain ⟨ha', hb', hl', hw1'⟩ := hgoal _ _ _ _ _ hpE hqE hαE hβE hw1E
    rcases hc0 with (((h1 | h2) | h3) | h4) | h5
    · exact h1 ha'
    · exact h2 hb'
    · exact h3 hl'
    · rw [hw1'] at h4; cases h4
    · exact hno ⟨fun k => c0 ⟨k.val, by have := k.isLt; omega⟩, by simpa [hqE, Fin.eta] using h5⟩
  · intro hrv b
    by_cases hi : (indexOnes.apply false ((List.ofFn b).take n)).length < F.q
    · let i : Fin F.q := ⟨(indexOnes.apply false ((List.ofFn b).take n)).length, hi⟩
      by_cases hprem :
          (∀ j : Fin i.val, b ⟨n + j.val, by have := j.isLt; omega⟩ = true →
            (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
              (Fin.append (fun k : Fin j.val => b ⟨n + k.val, by have := k.isLt; have := j.isLt; omega⟩)
                (AdaptiveSATBlocks.readTable (fun k : Fin (F.q * F.witnessBits) => b ⟨3 * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩)
                  ⟨j.val, j.isLt.trans i.isLt⟩)) = true) ∧
          (∀ j : Fin i.val, b ⟨2 * n + j.val, by have := j.isLt; omega⟩ = true →
            (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
              (Fin.append (fun k : Fin j.val => b ⟨2 * n + k.val, by have := k.isLt; have := j.isLt; omega⟩)
                (AdaptiveSATBlocks.readTable (fun k : Fin (F.q * F.witnessBits) => b ⟨3 * n + n * n + k.val, by have := k.isLt; have := Nat.mul_le_mul hq hw; omega⟩)
                  ⟨j.val, j.isLt.trans i.isLt⟩)) = true) ∧
          LocalLE G.graph i (fun k => b ⟨n + k.val, by have := k.isLt; omega⟩)
            (fun k => b ⟨2 * n + k.val, by have := k.isLt; omega⟩) ∧
          (F.verify i).eval (Fin.append (fun k => b ⟨n + k.val, by have := k.isLt; omega⟩)
            (fun k => b ⟨3 * n + 2 * (n * n) + k.val, by omega⟩)) = true
      · obtain ⟨xt, hxt, hxE⟩ := (certifiedBefore_witness_iff F i _).mpr ⟨_, hprem.1⟩
        obtain ⟨yt, hyt, hyE⟩ := (certifiedBefore_witness_iff F i _).mpr ⟨_, hprem.2.1⟩
        obtain ⟨w0, hw0⟩ := hrv i xt yt hxt hyt (by simpa [hxE, hyE] using hprem.2.2.1)
          ⟨_, by simpa [hxE] using hprem.2.2.2⟩
        refine ⟨fun s => if hs : s.val < F.witnessBits then w0 ⟨s.val, hs⟩ else false, ?_⟩
        dsimp only [rvStepOk, rvStepOkAt]; simp only [hi, ↓reduceDIte]
        have hw0E : (F.verify i).eval (Fin.append (fun k : Fin i.val => b ⟨2 * n + k.val, by have := k.isLt; omega⟩)
            (fun k : Fin F.witnessBits => if hs : k.val < F.witnessBits then w0 ⟨k.val, hs⟩ else false)) = true := by
          have hwe : (fun k : Fin F.witnessBits => if hs : k.val < F.witnessBits then w0 ⟨k.val, hs⟩ else false) = w0 :=
            funext fun k => by simp [k.isLt]
          rw [hyE.symm, hwe]; exact hw0
        dsimp only [i] at hw0E
        rw [hw0E]; simp
      · refine ⟨fun _ => false, ?_⟩
        dsimp only [rvStepOk, rvStepOkAt]; simp only [hi, ↓reduceDIte, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, Bool.not_eq_false']
        by_cases h1 : ∀ j : Fin i.val, b ⟨n + j.val, by have := j.isLt; omega⟩ = true →
            (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
              (Fin.append (fun k : Fin j.val => b ⟨n + k.val, by have := k.isLt; have := j.isLt; omega⟩)
                (AdaptiveSATBlocks.readTable (fun k : Fin (F.q * F.witnessBits) => b ⟨3 * n + k.val, by have := k.isLt; omega⟩)
                  ⟨j.val, j.isLt.trans i.isLt⟩)) = true
        · by_cases h2 : ∀ j : Fin i.val, b ⟨2 * n + j.val, by have := j.isLt; omega⟩ = true →
              (F.verify ⟨j.val, j.isLt.trans i.isLt⟩).eval
                (Fin.append (fun k : Fin j.val => b ⟨2 * n + k.val, by have := k.isLt; have := j.isLt; omega⟩)
                  (AdaptiveSATBlocks.readTable (fun k : Fin (F.q * F.witnessBits) => b ⟨3 * n + n * n + k.val, by have := k.isLt; omega⟩)
                    ⟨j.val, j.isLt.trans i.isLt⟩)) = true
          · by_cases h3 : LocalLE G.graph i (fun k => b ⟨n + k.val, by have := k.isLt; omega⟩)
                (fun k => b ⟨2 * n + k.val, by have := k.isLt; omega⟩)
            · left; right; exact Bool.eq_false_iff.mpr fun h4 => hprem ⟨h1, h2, h3, h4⟩
            · left; left; right; exact h3
          · left; left; left; right; exact h2
        · left; left; left; left; exact h1
    · exact ⟨fun _ => false, by simp [rvStepOk, rvStepOkAt, hi]⟩

private theorem rvStepOk_tests {A : Type} {s : A → List Bool} {n : A → Nat}
    {F : A → RawSystem} (hqLe : ∀ a, (F a).q ≤ n a) (hwLe : ∀ a, (F a).witnessBits ≤ n a)
    {gBits : A → List Bool}
    {b : ∀ a, Transcript (n a + (n a + (n a + (n a * n a + (n a * n a + n a)))))}
    {c : ∀ a, Transcript (n a)}
    (hn : Counts s n) (hF : Writes s (fun a => (F a).encode)) (hg : Writes s gBits)
    (hb : Writes s (fun a => List.ofFn (b a))) (hc : Writes s (fun a => List.ofFn (c a))) :
    Tests s (fun a => rvStepOk (n a) (F a) (hqLe a) (hwLe a) (gBits a) (b a) (c a)) := by
  obtain ⟨hq, hwb, _⟩ := rawSystem_params_writes hF
  let iv (a : A) := (indexOnes.apply false ((List.ofFn (b a)).take (n a))).length
  have hiv : Counts s iv := (hb.take hn).ones
  let inB (a : A) := iv a < (F a).q
  refine Writes.decideCases (p := inB) ((hiv.lt hq).same fun a => by simp [inB]) ?_
    ((Writes.fixed _ [true]).eq fun a => by
      have : ¬ iv a.1 < (F a.1).q := a.2
      simp [rvStepOk, rvStepOkAt, show ¬ (indexOnes.apply false ((List.ofFn (b a.1)).take (n a.1))).length < (F a.1).q from this])
  let sub : Subtype inB → A := Subtype.val
  have hn2 : Counts (fun a => s (sub a)) (fun a => n a.1) := hn.reindex sub
  have hF2 : Writes (fun a => s (sub a)) (fun a => (F a.1).encode) := hF.reindex sub
  have hg2 : Writes (fun a => s (sub a)) (fun a => gBits a.1) := hg.reindex sub
  have hb2 : Writes (fun a => s (sub a)) (fun a => List.ofFn (b a.1)) := hb.reindex sub
  have hc2 : Writes (fun a => s (sub a)) (fun a => List.ofFn (c a.1)) := hc.reindex sub
  have hq2 : Counts (fun a => s (sub a)) (fun a => (F a.1).q) := hq.reindex sub
  have hwb2 : Counts (fun a => s (sub a)) (fun a => (F a.1).witnessBits) := hwb.reindex sub
  have hiv2 : Counts (fun a => s (sub a)) (fun a => iv a.1) := hiv.reindex sub
  have hnn := hn2.mul hn2
  let iOf (a : Subtype inB) : Fin (F a.1).q := ⟨iv a.1, a.2⟩
  let pOf (a : Subtype inB) : History (iOf a) := fun k =>
    b a.1 ⟨n a.1 + k.val, by have := hqLe a.1; have := k.isLt; have := a.2; omega⟩
  let qOf (a : Subtype inB) : History (iOf a) := fun k =>
    b a.1 ⟨2 * n a.1 + k.val, by have := hqLe a.1; have := k.isLt; have := a.2; omega⟩
  let αOf (a : Subtype inB) : Transcript ((F a.1).q * (F a.1).witnessBits) := fun k =>
    b a.1 ⟨3 * n a.1 + k.val, by have := Nat.mul_le_mul (hqLe a.1) (hwLe a.1); have := k.isLt; omega⟩
  let βOf (a : Subtype inB) : Transcript ((F a.1).q * (F a.1).witnessBits) := fun k =>
    b a.1 ⟨3 * n a.1 + n a.1 * n a.1 + k.val, by have := Nat.mul_le_mul (hqLe a.1) (hwLe a.1); have := k.isLt; omega⟩
  let w1Of (a : Subtype inB) : Transcript (F a.1).witnessBits := fun k =>
    b a.1 ⟨3 * n a.1 + 2 * (n a.1 * n a.1) + k.val, by have := hwLe a.1; have := k.isLt; omega⟩
  let w0Of (a : Subtype inB) : Transcript (F a.1).witnessBits := fun k =>
    c a.1 ⟨k.val, by have := hwLe a.1; have := k.isLt; omega⟩
  have hpW : Writes _ (fun a => List.ofFn (pOf a)) := ((hb2.drop hn2).take hiv2).eq fun a => by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn, iOf, iv]
      have := hqLe a.1; have : iv a.1 < (F a.1).q := a.2; dsimp only [iv] at this; omega
    · intro _ _ _; simp [pOf]
  have hqW : Writes _ (fun a => List.ofFn (qOf a)) := ((hb2.drop ((Counts.constant _ 2).mul hn2)).take hiv2).eq fun a => by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn, iOf, iv]
      have := hqLe a.1; have : iv a.1 < (F a.1).q := a.2; dsimp only [iv] at this; omega
    · intro _ _ _; simp [qOf]
  have hαW : Writes _ (fun a => List.ofFn (αOf a)) := ((hb2.drop ((Counts.constant _ 3).mul hn2)).take (hq2.mul hwb2)).eq fun a => by
    apply List.ext_getElem <;> simp [αOf]; have := Nat.mul_le_mul (hqLe a.1) (hwLe a.1); omega
  have hβW : Writes _ (fun a => List.ofFn (βOf a)) :=
    ((hb2.drop (((Counts.constant _ 3).mul hn2).add hnn)).take (hq2.mul hwb2)).eq fun a => by
      apply List.ext_getElem <;> simp [βOf]; have := Nat.mul_le_mul (hqLe a.1) (hwLe a.1); omega
  have hw1W : Writes _ (fun a => List.ofFn (w1Of a)) :=
    ((hb2.drop (((Counts.constant _ 3).mul hn2).add ((Counts.constant _ 2).mul hnn))).take hwb2).eq fun a => by
      apply List.ext_getElem <;> simp [w1Of]; have := hwLe a.1; omega
  have hw0W : Writes _ (fun a => List.ofFn (w0Of a)) := (hc2.take hwb2).eq fun a => by
    apply List.ext_getElem <;> simp [w0Of]; exact hwLe a.1
  have hc1 := prefixCertified_checks hF2 iOf hiv2 pOf hpW αOf hαW
  have hc2 := prefixCertified_checks hF2 iOf hiv2 qOf hqW βOf hβW
  have hle := localLE_raw_checks hq2 hg2 iOf hiv2 pOf qOf hpW hqW
  have ev1 := evalRawVerify_tests hF2 iOf hiv2 pOf hpW w1Of hw1W
  have ev0 := evalRawVerify_tests hF2 iOf hiv2 qOf hqW w0Of hw0W
  refine (((((hc1.and hc2).and hle).and ev1.isTrue).and ev0.not.isTrue)).not.same fun a => ?_
  have hi' : (indexOnes.apply false ((List.ofFn (b a.1)).take (n a.1))).length < (F a.1).q := a.2
  dsimp only [rvStepOk, rvStepOkAt, sub]
  rw [dite_eq_left hi']
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, Bool.and_eq_true, ne_eq,
    iOf, pOf, qOf, αOf, βOf, w1Of, w0Of, iv]

private theorem encodeSigns_from_raw {A : Type} {s : A → List Bool} {q : A → Nat} {gBits : A → List Bool}
    (hq : Counts s q) (hg : Writes s gBits) :
    Writes s (fun a => encodeSigns (ThresholdEncoding.readSigns (q a) (gBits a))) := by
  let q2 := fun a => q a * q a
  have hq2 := hq.mul hq
  have col := Counts.column s q2
  have rq := hq.row q2
  have rg := hg.row q2
  have ci := col.div rq
  have cj := col.mod rq
  have hlt := cj.lt ci
  refine encodeSigns_writes hq _ ?_ ?_
  · refine (hlt.and (rg.bit ((rq.mul ci).add cj))).same fun z => ?_
    dsimp only [ci, cj, q2]
    let ij := finProdFinEquiv.symm z.2
    have h1 : ij.1.val = z.2.val / q z.1 := rfl
    have h2 : ij.2.val = z.2.val % q z.1 := rfl
    change (decide (z.2.val % q z.1 < z.2.val / q z.1) && _) = if h : ij.2.val < ij.1.val then _ else false
    by_cases h : ij.2.val < ij.1.val
    · have h' : z.2.val % q z.1 < z.2.val / q z.1 := h
      rw [dite_eq_left h, decide_eq_true h', Bool.true_and]
      change (gBits z.1)[q z.1 * ij.1.val + ij.2.val]?.getD false =
        (gBits z.1)[ij.2.val + q z.1 * ij.1.val]?.getD false
      rw [Nat.add_comm]
    · have h' : ¬ (z.2.val % q z.1 < z.2.val / q z.1) := h
      rw [dite_eq_right h, decide_eq_false h', Bool.false_and]
  · refine (hlt.and ((rg.drop (rq.mul rq)).bit ((rq.mul ci).add cj))).same fun z => ?_
    dsimp only [ci, cj, q2]
    let ij := finProdFinEquiv.symm z.2
    have h1 : ij.1.val = z.2.val / q z.1 := rfl
    have h2 : ij.2.val = z.2.val % q z.1 := rfl
    change (decide (z.2.val % q z.1 < z.2.val / q z.1) && _) = if h : ij.2.val < ij.1.val then _ else false
    by_cases h : ij.2.val < ij.1.val
    · have h' : z.2.val % q z.1 < z.2.val / q z.1 := h
      rw [dite_eq_left h, decide_eq_true h', Bool.true_and]
      change ((gBits z.1).drop (q z.1 * q z.1))[q z.1 * ij.1.val + ij.2.val]?.getD false =
        ((gBits z.1).drop (q z.1 * q z.1))[ij.2.val + q z.1 * ij.1.val]?.getD false
      rw [Nat.add_comm]
    · have h' : ¬ (z.2.val % q z.1 < z.2.val / q z.1) := h
      rw [dite_eq_right h, decide_eq_false h', Bool.false_and]

theorem minCertGraph_in_sigmaThree : InSigmaThree MinCertGraph := by
  let pa : Polynomial Nat := C 2 * (X * X)
  let pb : Polynomial Nat := X + (X + (X + (X * X + (X * X + X))))
  let pc : Polynomial Nat := X
  let test (bits : List Bool) (a : Transcript (pa.eval bits.length))
      (b : Transcript (pb.eval bits.length)) (c : Transcript (pc.eval bits.length)) : Bool :=
    match hdec : decodeMinCertQuery bits with
    | none => false
    | some (F, K) =>
      have hsp := decodeMinCertQuery_spec hdec
      have hqLe : F.q ≤ bits.length := hsp.choose_spec.2.2.1
      have hwLe : F.witnessBits ≤ bits.length := hsp.choose_spec.2.2.2
      let gBits := (List.ofFn a).take (2 * (F.q * F.q))
      let b' : Transcript (bits.length + (bits.length + (bits.length +
          (bits.length * bits.length + (bits.length * bits.length + bits.length))))) :=
        fun s => b (s.cast (by simp [pb]))
      let c' : Transcript bits.length := fun s => c (s.cast (by simp [pc]))
      decide (signCount (ThresholdEncoding.readSigns F.q gBits) ≤ K) &&
        rvStepOk bits.length F hqLe hwLe gBits b' c'
  have htest_none {bits a b c} (hn : decodeMinCertQuery bits = none) : test bits a b c = false := by
    dsimp only [test]; split <;> simp_all
  have htest_some {bits a b c F K} (hs : decodeMinCertQuery bits = some (F, K)) :
      test bits a b c =
        let hsp := decodeMinCertQuery_spec hs
        decide (signCount (ThresholdEncoding.readSigns F.q ((List.ofFn a).take (2 * (F.q * F.q)))) ≤ K) &&
          rvStepOk bits.length F hsp.choose_spec.2.2.1 hsp.choose_spec.2.2.2
            ((List.ofFn a).take (2 * (F.q * F.q)))
            (fun s => b (s.cast (by simp [pb]))) (fun s => c (s.cast (by simp [pc]))) := by
    dsimp only [test]; split
    · simp_all
    · rename_i F' K' h'; obtain ⟨rfl, rfl⟩ := Option.some.inj (h'.symm.trans hs); rfl
  refine sigmaThree_of_tests pa pb pc test ?_ ?_
  · let D := Σ bits : List Bool, Transcript (pa.eval bits.length) ×
        Transcript (pb.eval bits.length) × Transcript (pc.eval bits.length)
    let src : D → List Bool := fun z =>
      PackFourTM.packed z.1 (List.ofFn z.2.1) (List.ofFn z.2.2.1) (List.ofFn z.2.2.2)
    obtain ⟨hw, ha, hb, hc⟩ := read_packed (s := src) (Writes.input src)
    let good (z : D) := (decodeMinCertQuery z.1).isSome = true
    refine Writes.decideCases (p := good) ((isValidMinCertQuery_tests hw).same fun z => by simp [good]) ?_
      ((Writes.fixed _ [false]).eq fun z => by
        have hn : decodeMinCertQuery z.1.1 = none := Option.not_isSome_iff_eq_none.mp (by simpa [good] using z.2)
        simp [htest_none hn])
    let sub : Subtype good → D := Subtype.val
    let src2 := fun z : Subtype good =>
      PackFourTM.packed z.1.1 (List.ofFn z.1.2.1) (List.ofFn z.1.2.2.1) (List.ofFn z.1.2.2.2)
    have hw2 : Writes src2 (fun z => z.1.1) := hw.reindex sub
    have ha2 : Writes src2 (fun z => List.ofFn z.1.2.1) := ha.reindex sub
    have hb2 : Writes src2 (fun z => List.ofFn z.1.2.2.1) := hb.reindex sub
    have hc2 : Writes src2 (fun z => List.ofFn z.1.2.2.2) := hc.reindex sub
    let entry (z : Subtype good) := (decodeMinCertQuery z.1.1).get z.2
    have hget0 (z : Subtype good) : decodeMinCertQuery z.1.1 = some (entry z) := (Option.some_get z.2).symm
    let kBitsOf (z : Subtype good) := Classical.choose (decodeMinCertQuery_spec (hget0 z))
    have hkSpec (z : Subtype good) : z.1.1 = frame (entry z).1.encode (kBitsOf z) ∧
        (entry z).2 = readNat (kBitsOf z) ∧ (entry z).1.q ≤ z.1.1.length ∧ (entry z).1.witnessBits ≤ z.1.1.length :=
      Classical.choose_spec (decodeMinCertQuery_spec (hget0 z))
    obtain ⟨hF, hkW⟩ := read_frame (w := fun z => (entry z).1.encode) (r := kBitsOf) (hw2.eq fun z => (hkSpec z).1)
    have hq := (rawSystem_params_writes hF).1
    have hgBits := ha2.take ((Counts.constant _ 2).mul (hq.mul hq))
    have hcnt := countLeReadNat_tests (signCount_counts hq hgBits) hkW
    have hb' : Writes src2 (fun z : Subtype good => List.ofFn (fun s : Fin (z.1.1.length +
        (z.1.1.length + (z.1.1.length + (z.1.1.length * z.1.1.length +
          (z.1.1.length * z.1.1.length + z.1.1.length))))) => z.1.2.2.1 (s.cast (by simp [pb])))) :=
      hb2.eq fun z => by apply List.ext_getElem <;> simp [pb]
    have hc' : Writes src2 (fun z : Subtype good => List.ofFn (fun s : Fin z.1.1.length =>
        z.1.2.2.2 (s.cast (by simp [pc])))) :=
      hc2.eq fun z => by apply List.ext_getElem <;> simp [pc]
    have hrv := rvStepOk_tests (fun z => (hkSpec z).2.2.1) (fun z => (hkSpec z).2.2.2)
      hw2.length hF hgBits hb' hc'
    refine (hcnt.and hrv).same fun z => ?_
    dsimp only
    rw [htest_some (hget0 z)]
    dsimp only
    have hK : decide (signCount (ThresholdEncoding.readSigns (entry z).1.q ((List.ofFn z.1.2.1).take (2 * ((entry z).1.q * (entry z).1.q)))) ≤ readNat (kBitsOf z)) =
        decide (signCount (ThresholdEncoding.readSigns (entry z).1.q ((List.ofFn z.1.2.1).take (2 * ((entry z).1.q * (entry z).1.q)))) ≤ (entry z).2) := by
      rw [← (hkSpec z).2.1]
    exact congrArg (fun x => x && _) hK
  · intro bits
    cases hdec : decodeMinCertQuery bits with
    | none => simp [MinCertGraph, hdec, htest_none hdec]
    | some fk =>
      obtain ⟨F, K⟩ := fk
      obtain ⟨_, _, _, hqLe, hwLe⟩ := decodeMinCertQuery_spec hdec
      have hpa : pa.eval bits.length = 2 * (bits.length * bits.length) := by simp [pa]
      have hpb : pb.eval bits.length = bits.length + (bits.length + (bits.length +
          (bits.length * bits.length + (bits.length * bits.length + bits.length)))) := by simp [pb]
      have hpc : pc.eval bits.length = bits.length := by simp [pc]
      simp only [MinCertGraph, hdec, Option.some.injEq, exists_eq_left']
      constructor
      · rintro ⟨G, hrv, hsc⟩
        let a : Transcript (pa.eval bits.length) := fun s => (encodeSigns G)[s.val]?.getD false
        have htake : (List.ofFn a).take (2 * (F.q * F.q)) = encodeSigns G := by
          have hgl : (encodeSigns G).length = 2 * (F.q * F.q) := by
            simp [encodeSigns, encodeSign, encodeTable]; omega
          have hle : 2 * (F.q * F.q) ≤ pa.eval bits.length := by
            have := Nat.mul_le_mul hqLe hqLe; omega
          apply List.ext_getElem
          · simp [hgl, hle]
          · intro s hs1 _
            have hsl : s < (encodeSigns G).length := by simp [hle] at hs1; omega
            simp [a, List.getElem?_eq_getElem hsl]
        have hrs : ThresholdEncoding.readSigns F.q (encodeSigns G) = G := by
          simpa using readSigns_encode G []
        refine ⟨a, fun b => ?_⟩
        obtain ⟨c', hc'⟩ := (rvStepOk_iff hqLe hwLe (encodeSigns G)).mpr (hrs.symm ▸ hrv)
          (fun s => b (s.cast hpb.symm))
        refine ⟨fun s => c' (s.cast hpc), ?_⟩
        exact (htest_some (a := a) (b := b) (c := fun s => c' (s.cast hpc)) hdec).trans (by
          dsimp only; rw [htake, hrs, decide_eq_true hsc, Bool.true_and]; exact hc')
      · rintro ⟨a, ha⟩
        let gBits := (List.ofFn a).take (2 * (F.q * F.q))
        refine ⟨ThresholdEncoding.readSigns F.q gBits, ?_, ?_⟩
        · apply (rvStepOk_iff hqLe hwLe gBits).mp
          intro b'
          obtain ⟨c, hc⟩ := ha (fun s => b' (s.cast hpb))
          have hc' := (htest_some (a := a) (b := fun s => b' (s.cast hpb)) (c := c) hdec).symm.trans hc
          dsimp only at hc'
          exact ⟨fun s => c (s.cast hpc.symm), (Bool.and_eq_true _ _ |>.mp hc').2⟩
        · obtain ⟨c, hc⟩ := ha (fun _ => false)
          have hc' := (htest_some (a := a) (b := fun _ => false) (c := c) hdec).symm.trans hc
          dsimp only at hc'
          exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc').1

/-- §E.7.1: Prefix-extension language `MinCertGraphPrefix` is also in `Σ₃ᴾ`. -/
theorem minCertGraphPrefix_in_sigmaThree : InSigmaThree MinCertGraphPrefix := by
  let pa : Polynomial Nat := C 2 * (X * X)
  let pb : Polynomial Nat := X + (X + (X + (X * X + (X * X + X))))
  let pc : Polynomial Nat := X
  let parsePrefix (bits : List Bool) : Option (RawSystem × Nat × List Bool) :=
    match readUnary bits with
    | none => none
    | some (l, r0) =>
      if l ≤ r0.length then
        let fkBits := r0.take l
        let pref := r0.drop l
        match readUnary fkBits with
        | none => none
        | some (fl, r1) =>
          if fl ≤ r1.length then
            match RawSystem.decode (r1.take fl) with
            | none => none
            | some F =>
              let kBits := r1.drop fl
              if kBits.headD true then some (F, readNat kBits, pref) else none
          else none
      else none
  have hparse_iff (bits : List Bool) (F : RawSystem) (K : Nat) (pref : List Bool) :
      parsePrefix bits = some (F, K, pref) ↔ bits = encodeMinCertPrefixQuery F K pref := by
    constructor
    · intro h
      dsimp only [parsePrefix] at h
      split at h
      · cases h
      · rename_i l r0 hu0
        split_ifs at h with hle0
        split at h
        · cases h
        · rename_i fl r1 hu1
          split_ifs at h with hle1 hhd
          · split at h
            · cases h
            · rename_i F' hF
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hFe := rawSystem_decode_exact hF
              have hcan := encodeNat_canonical (r1.drop fl) hhd
              have hfl : fl = F'.encode.length := by rw [← hFe, List.length_take, min_eq_left hle1]
              have hfk : r0.take l = encodeMinCertQuery F' (readNat (r1.drop fl)) := by
                rw [readUnary_prefix hu1, encodeMinCertQuery, frame, List.append_assoc, ← hfl, ← hFe, hcan, List.take_append_drop]
              have hl : l = (encodeMinCertQuery F' (readNat (r1.drop fl))).length := by
                rw [← hfk, List.length_take, min_eq_left hle0]
              rw [readUnary_prefix hu0, encodeMinCertPrefixQuery, frame, List.append_assoc, ← hl, ← hfk, List.take_append_drop]
          · split at h <;> cases h
    · rintro rfl
      have hru1 : readUnary (encodeMinCertPrefixQuery F K pref) = some ((encodeMinCertQuery F K).length, encodeMinCertQuery F K ++ pref) := by
        simp [encodeMinCertPrefixQuery, frame, List.append_assoc, readUnary_encode]
      have hru2 : readUnary (encodeMinCertQuery F K) = some (F.encode.length, F.encode ++ encodeNat K) := by
        simp [encodeMinCertQuery, frame, List.append_assoc, readUnary_encode]
      dsimp only [parsePrefix]
      rw [hru1]
      simp only [List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left, List.drop_left,
        hru2, rawSystem_decode_encode, encodeNat_headD, readNat_encode]
  let test (bits : List Bool) (a : Transcript (pa.eval bits.length))
      (b : Transcript (pb.eval bits.length)) (c : Transcript (pc.eval bits.length)) : Bool :=
    match hp : parsePrefix bits with
    | none => false
    | some (F, K, pref) =>
      have hbe := (hparse_iff bits F K pref).mp hp
      have hFl : F.encode.length ≤ bits.length := by
        rw [hbe, encodeMinCertPrefixQuery, encodeMinCertQuery, frame, frame]; simp; omega
      let gBits := (List.ofFn a).take (2 * (F.q * F.q))
      let G := ThresholdEncoding.readSigns F.q gBits
      let b' : Transcript (bits.length + (bits.length + (bits.length +
          (bits.length * bits.length + (bits.length * bits.length + bits.length))))) :=
        fun s => b (s.cast (by simp [pb]))
      let c' : Transcript bits.length := fun s => c (s.cast (by simp [pc]))
      decide (signCount G ≤ K) && decide (pref <+: encodeSigns G) &&
        rvStepOk bits.length F ((rawSystem_q_le_len F).trans hFl) ((rawSystem_w_le_len F).trans hFl) gBits b' c'
  have htest_none {bits a b c} (hn : parsePrefix bits = none) : test bits a b c = false := by
    dsimp only [test]; split <;> simp_all
  have htest_some {bits a b c F K pref} (hs : parsePrefix bits = some (F, K, pref)) :
      test bits a b c =
        let hFl : F.encode.length ≤ bits.length := by
          rw [(hparse_iff bits F K pref).mp hs, encodeMinCertPrefixQuery, encodeMinCertQuery, frame, frame]; simp; omega
        let gBits := (List.ofFn a).take (2 * (F.q * F.q))
        let G := ThresholdEncoding.readSigns F.q gBits
        decide (signCount G ≤ K) && decide (pref <+: encodeSigns G) &&
          rvStepOk bits.length F ((rawSystem_q_le_len F).trans hFl) ((rawSystem_w_le_len F).trans hFl) gBits
            (fun s => b (s.cast (by simp [pb]))) (fun s => c (s.cast (by simp [pc]))) := by
    dsimp only [test]; split
    · simp_all
    · rename_i F' K' p' h'; obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj (h'.symm.trans hs); rfl
  refine sigmaThree_of_tests pa pb pc test ?_ ?_
  · let D := Σ bits : List Bool, Transcript (pa.eval bits.length) ×
        Transcript (pb.eval bits.length) × Transcript (pc.eval bits.length)
    let src : D → List Bool := fun z =>
      PackFourTM.packed z.1 (List.ofFn z.2.1) (List.ofFn z.2.2.1) (List.ofFn z.2.2.2)
    obtain ⟨hw, ha, hb, hc⟩ := read_packed (s := src) (Writes.input src)
    let l := fun z : D => (indexOnes.apply false z.1).length
    let r0 := fun z : D => z.1.drop (l z + 1)
    let fk := fun z : D => (r0 z).take (l z)
    let fl := fun z : D => (indexOnes.apply false (fk z)).length
    let r1 := fun z : D => (fk z).drop (fl z + 1)
    have hu0 := hasUnary_tests hw
    have hl : Counts _ l := hw.ones
    have hr0 : Writes _ r0 := hw.drop (hl.add (Counts.constant _ 1))
    have hfk : Writes _ fk := hr0.take hl
    have hu1 := hasUnary_tests hfk
    have hfl : Counts _ fl := hfk.ones
    have hr1 : Writes _ r1 := hfk.drop (hfl.add (Counts.constant _ 1))
    have hkBits := hr1.drop hfl
    have hhd : Tests _ (fun z => (r1 z |>.drop (fl z)).headD true) :=
      ((hkBits.length.equal (Counts.constant _ 0)).or hkBits.head).same fun z => by
        cases h : (r1 z).drop (fl z) with
        | nil => simp
        | cons hd tl => cases hd <;> simp
    have hvalid : Tests src (fun z : D => (parsePrefix z.1).isSome) := by
      refine (hu0.and ((hl.le hr0.length).and (hu1.and ((hfl.le hr1.length).and
        ((isValidRawSystem_tests (hr1.take hfl)).and hhd))))).same fun z => Bool.eq_iff_iff.mpr ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq, parsePrefix]
      cases h0 : readUnary z.1 with
      | none => simp
      | some p0 =>
        obtain ⟨lv, r0v⟩ := p0; obtain ⟨hlv, hr0v⟩ := readUnary_some_vals h0
        simp only [Option.isSome_some, true_and, show l z = lv from hlv,
          show r0 z = r0v by dsimp [r0, l]; rw [hlv, hr0v], show fk z = r0v.take lv by dsimp [fk, r0, l]; rw [hlv, hr0v]]
        split_ifs with hle0
        · cases h1 : readUnary (r0v.take lv) with
          | none => simp [hle0]
          | some p1 =>
            obtain ⟨flv, r1v⟩ := p1; obtain ⟨hflv, hr1v⟩ := readUnary_some_vals h1
            simp only [hle0, true_and, Option.isSome_some, show fl z = flv by dsimp [fl, fk, r0, l]; rw [hlv, hr0v, hflv],
              show r1 z = r1v by dsimp [r1, fl, fk, r0, l]; rw [hlv, hr0v, hflv, hr1v]]
            by_cases hle1 : flv ≤ r1v.length
            · simp only [hle1, true_and, ↓reduceIte]
              cases RawSystem.decode (r1v.take flv) with
              | none => simp
              | some F =>
                simp only [Option.isSome_some, true_and]
                by_cases hhd1 : (r1v.drop flv).headD true = true <;>
                  simp only [hhd1, ↓reduceIte, Option.isSome_some, Option.isSome_none, Bool.false_eq_true]
            · simp [hle1]
        · simp [hle0]
    let good (z : D) := (parsePrefix z.1).isSome = true
    refine Writes.decideCases (p := good) (hvalid.same fun z => by simp [good]) ?_
      ((Writes.fixed _ [false]).eq fun z => by
        have hn : parsePrefix z.1.1 = none := Option.not_isSome_iff_eq_none.mp (by simpa [good] using z.2)
        simp [htest_none hn])
    let sub : Subtype good → D := Subtype.val
    let src2 := fun z : Subtype good =>
      PackFourTM.packed z.1.1 (List.ofFn z.1.2.1) (List.ofFn z.1.2.2.1) (List.ofFn z.1.2.2.2)
    have hw2 : Writes src2 (fun z => z.1.1) := hw.reindex sub
    have ha2 : Writes src2 (fun z => List.ofFn z.1.2.1) := ha.reindex sub
    have hb2 : Writes src2 (fun z => List.ofFn z.1.2.2.1) := hb.reindex sub
    have hc2 : Writes src2 (fun z => List.ofFn z.1.2.2.2) := hc.reindex sub
    let entry (z : Subtype good) := (parsePrefix z.1.1).get z.2
    have hget0 (z : Subtype good) : parsePrefix z.1.1 = some (entry z) := (Option.some_get z.2).symm
    have hbe (z : Subtype good) : z.1.1 = encodeMinCertPrefixQuery (entry z).1 (entry z).2.1 (entry z).2.2 :=
      (hparse_iff z.1.1 (entry z).1 (entry z).2.1 (entry z).2.2).mp (hget0 z)
    obtain ⟨hfkW, hprefW⟩ := read_frame (w := fun z => encodeMinCertQuery (entry z).1 (entry z).2.1)
      (r := fun z => (entry z).2.2) (hw2.eq hbe)
    obtain ⟨hF, hkW⟩ := read_frame (w := fun z => (entry z).1.encode)
      (r := fun z => encodeNat (entry z).2.1) hfkW
    have hq := (rawSystem_params_writes hF).1
    have hgBits := ha2.take ((Counts.constant _ 2).mul (hq.mul hq))
    have hcnt := countLeReadNat_tests (signCount_counts hq hgBits) hkW
    have hcanG := encodeSigns_from_raw hq hgBits
    have hpref := isPrefix_tests hprefW hcanG
    have hb' : Writes src2 (fun z : Subtype good => List.ofFn (fun s : Fin (z.1.1.length +
        (z.1.1.length + (z.1.1.length + (z.1.1.length * z.1.1.length +
          (z.1.1.length * z.1.1.length + z.1.1.length))))) => z.1.2.2.1 (s.cast (by simp [pb])))) :=
      hb2.eq fun z => by apply List.ext_getElem <;> simp [pb]
    have hc' : Writes src2 (fun z : Subtype good => List.ofFn (fun s : Fin z.1.1.length =>
        z.1.2.2.2 (s.cast (by simp [pc])))) :=
      hc2.eq fun z => by apply List.ext_getElem <;> simp [pc]
    have hFl (z : Subtype good) : (entry z).1.encode.length ≤ z.1.1.length := by
      rw [hbe z, encodeMinCertPrefixQuery, encodeMinCertQuery, frame, frame]; simp; omega
    have hrv := rvStepOk_tests (fun z => (rawSystem_q_le_len _).trans (hFl z))
      (fun z => (rawSystem_w_le_len _).trans (hFl z)) hw2.length hF hgBits hb' hc'
    refine ((hcnt.and hpref).and hrv).same fun z => ?_
    dsimp only
    rw [htest_some (hget0 z)]
    simp only [readNat_encode]
    rfl
  · intro bits
    cases hp : parsePrefix bits with
    | none =>
      simp only [MinCertGraphPrefix, htest_none hp, Bool.false_eq_true, exists_const, forall_const, iff_false]
      rintro ⟨F, K, pref, hbe, _⟩
      rw [(hparse_iff bits F K pref).mpr hbe] at hp; cases hp
    | some tup =>
      obtain ⟨F, K, pref⟩ := tup
      have hbe := (hparse_iff bits F K pref).mp hp
      have hFl : F.encode.length ≤ bits.length := by
        rw [hbe, encodeMinCertPrefixQuery, encodeMinCertQuery, frame, frame]; simp; omega
      have hqLe := (rawSystem_q_le_len F).trans hFl
      have hwLe := (rawSystem_w_le_len F).trans hFl
      have hpa : pa.eval bits.length = 2 * (bits.length * bits.length) := by simp [pa]
      have hpb : pb.eval bits.length = bits.length + (bits.length + (bits.length +
          (bits.length * bits.length + (bits.length * bits.length + bits.length)))) := by simp [pb]
      have hpc : pc.eval bits.length = bits.length := by simp [pc]
      constructor
      · rintro ⟨F', K', pref', hbe', G, hrv, hsc, hpr⟩
        have hpe := (hparse_iff bits F' K' pref').mpr hbe'
        rw [hp, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hpe
        obtain ⟨rfl, rfl, rfl⟩ := hpe
        let a : Transcript (pa.eval bits.length) := fun s => (encodeSigns G)[s.val]?.getD false
        have htake : (List.ofFn a).take (2 * (F.q * F.q)) = encodeSigns G := by
          have hgl : (encodeSigns G).length = 2 * (F.q * F.q) := by
            simp [encodeSigns, encodeSign, encodeTable]; omega
          have hle : 2 * (F.q * F.q) ≤ pa.eval bits.length := by have := Nat.mul_le_mul hqLe hqLe; omega
          apply List.ext_getElem
          · simp [hgl, hle]
          · intro s hs1 _; have hsl : s < (encodeSigns G).length := by simp [hle] at hs1; omega
            simp [a, List.getElem?_eq_getElem hsl]
        have hrs : ThresholdEncoding.readSigns F.q (encodeSigns G) = G := by simpa using readSigns_encode G []
        refine ⟨a, fun b => ?_⟩
        obtain ⟨c', hc'⟩ := (rvStepOk_iff hqLe hwLe (encodeSigns G)).mpr (hrs.symm ▸ hrv) (fun s => b (s.cast hpb.symm))
        refine ⟨fun s => c' (s.cast hpc), ?_⟩
        exact (htest_some (a := a) (b := b) (c := fun s => c' (s.cast hpc)) hp).trans (by
          dsimp only; rw [htake, hrs, decide_eq_true hsc, decide_eq_true hpr]; exact hc')
      · rintro ⟨a, ha⟩
        let gBits := (List.ofFn a).take (2 * (F.q * F.q))
        refine ⟨F, K, pref, hbe, ThresholdEncoding.readSigns F.q gBits, ?_, ?_, ?_⟩
        · apply (rvStepOk_iff hqLe hwLe gBits).mp
          intro b'
          obtain ⟨c, hc⟩ := ha (fun s => b' (s.cast hpb))
          have hc' := (htest_some (a := a) (b := fun s => b' (s.cast hpb)) (c := c) hp).symm.trans hc
          dsimp only at hc'
          exact ⟨fun s => c (s.cast hpc.symm), (Bool.and_eq_true _ _ |>.mp hc').2⟩
        · obtain ⟨c, hc⟩ := ha (fun _ => false)
          have hc' := (htest_some (a := a) (b := fun _ => false) (c := c) hp).symm.trans hc
          dsimp only at hc'
          exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hc').1).1
        · obtain ⟨c, hc⟩ := ha (fun _ => false)
          have hc' := (htest_some (a := a) (b := fun _ => false) (c := c) hp).symm.trans hc
          dsimp only at hc'
          exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hc').1).2

/-! ### 3. E6 tag-parity forcing gadget semantics -/

namespace E6

theorem logPad_pos (n₀ : Nat) : 1 ≤ logPad n₀ := le_max_left 1 _
theorem padN_ge_two (n₀ : Nat) : 2 ≤ padN n₀ :=
  (show 2 ^ 1 ≤ 2 ^ logPad n₀ from Nat.pow_le_pow_right (by decide) (logPad_pos n₀))
theorem le_padN (n₀ : Nat) : n₀ ≤ padN n₀ :=
  (Nat.le_pow_clog (by decide) n₀).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
theorem padN_le (n₀ : Nat) : padN n₀ ≤ 2 * n₀ + 2 := by
  unfold padN logPad
  by_cases h : Nat.clog 2 n₀ ≤ 1
  · rw [max_eq_left h]; omega
  · rw [max_eq_right (by omega)]; exact (pow_clog_two_le n₀).trans (by omega)

theorem tagLen_ge (n₀ m₀ : Nat) : 5 ≤ tagLen n₀ m₀ := by
  have := padN_ge_two n₀; have := logPad_pos n₀; unfold tagLen; omega

theorem parityPrefix_zero {arity : Nat} (v : Transcript arity) :
    parityPrefix 0 (Nat.zero_le _) v = false := rfl

theorem parityPrefix_succ {arity k : Nat} (hk : k + 1 ≤ arity) (v : Transcript arity) :
    parityPrefix (k + 1) hk v = Bool.xor (parityPrefix k (by omega) v) (v ⟨k, by omega⟩) := by
  unfold parityPrefix
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  rfl

theorem parityPrefix_congr {arity k : Nat} (hk : k ≤ arity) {u v : Transcript arity}
    (h : ∀ r (hr : r < k), u ⟨r, by omega⟩ = v ⟨r, by omega⟩) :
    parityPrefix k hk u = parityPrefix k hk v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [parityPrefix_succ, parityPrefix_succ, ih _ (fun r hr => h r (by omega)), h k (Nat.lt_succ_self k)]

theorem parityPrefix_flip {arity k : Nat} (hk : k ≤ arity) {u v : Transcript arity}
    (r : Nat) (hr : r < k) (hdiff : u ⟨r, by omega⟩ ≠ v ⟨r, by omega⟩)
    (hsame : ∀ s (hs : s < k), s ≠ r → u ⟨s, by omega⟩ = v ⟨s, by omega⟩) :
    parityPrefix k hk u = !(parityPrefix k hk v) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [parityPrefix_succ, parityPrefix_succ]
    by_cases hrk : r = k
    · subst hrk
      rw [parityPrefix_congr _ (fun s hs => hsame s (by omega) (by omega))]
      cases pa : parityPrefix r _ v <;> cases ua : u ⟨r, by omega⟩ <;> cases va : v ⟨r, by omega⟩ <;> simp_all
    · rw [ih _ (by omega) (by omega) (fun s hs hne => hsame s (by omega) hne), hsame k (Nat.lt_succ_self k) (Ne.symm hrk)]
      cases pa : parityPrefix k _ v <;> cases va : v ⟨k, by omega⟩ <;> rfl

theorem guardFormula_eval (n₀ m₀ r₀ : Nat) (v : Transcript (guardIdx n₀ m₀ + r₀)) :
    let s := v ⟨sIdx, by simp [guardIdx, tagLen, sIdx]⟩
    let X' : Transcript (padN n₀) := fun i => v ⟨xIdx i.val, by simp [guardIdx, tagLen, xIdx]; omega⟩
    let J : Transcript (logPad n₀) := fun r => v ⟨jIdx n₀ m₀ r.val, by simp [guardIdx, tagLen, jIdx]; omega⟩
    (guardFormula n₀ m₀ r₀).eval v = true ↔
      (∀ (i : Fin (padN n₀)) (b : Bool), v ⟨dIdx n₀ m₀ i.val b, by have := i.isLt; simp [guardIdx, dIdx]; cases b <;> simp <;> omega⟩ = false) ∨
      (∀ (i : Fin (padN n₀)) (b : Bool), v ⟨dIdx n₀ m₀ i.val b, by have := i.isLt; simp [guardIdx, dIdx]; cases b <;> simp <;> omega⟩ = patternBit s X' J i b) := by
  have hmatch (i : Fin (padN n₀)) :
      (matchJFormula n₀ m₀ r₀ i.val).eval v = true ↔
        binaryValue (fun r : Fin (logPad n₀) => v ⟨jIdx n₀ m₀ r.val, by simp [guardIdx, tagLen, jIdx]; omega⟩) = i.val := by
    simp only [matchJFormula, UnboundedFormula.eval_all]
    constructor
    · intro h
      have hJ : (fun r : Fin (logPad n₀) => v ⟨jIdx n₀ m₀ r.val, by simp [guardIdx, tagLen, jIdx]; omega⟩) =
          binaryTranscript (logPad n₀) i.val := by
        funext r; have hr := h r
        cases hb : binaryTranscript (logPad n₀) i.val r <;> simp [hb] at hr ⊢ <;> exact hr
      rw [hJ, binaryValue_encode, Nat.mod_eq_of_lt (show i.val < 2 ^ logPad n₀ from i.isLt)]
    · intro h r
      have hJ := congrFun (congrArg (binaryTranscript (logPad n₀)) h) r
      rw [encode_binaryValue] at hJ
      rw [← hJ]; cases hv : v ⟨jIdx n₀ m₀ r.val, by simp [guardIdx, tagLen, jIdx]; omega⟩ <;> simp [hv]
  have hpat (i : Fin (padN n₀)) (b : Bool) :
      (patternFormula n₀ m₀ r₀ i b).eval v =
        patternBit (v ⟨sIdx, by simp [guardIdx, tagLen, sIdx]⟩)
          (fun i => v ⟨xIdx i.val, by simp [guardIdx, tagLen, xIdx]; omega⟩)
          (fun r => v ⟨jIdx n₀ m₀ r.val, by simp [guardIdx, tagLen, jIdx]; omega⟩) i b := by
    simp only [patternFormula, UnboundedFormula.eval_select, UnboundedFormula.eval_input, patternBit]
    by_cases hs : v ⟨sIdx, by simp [guardIdx, tagLen, sIdx]⟩ = true
    · simp only [hs, ↓reduceIte]
      exact Bool.eq_iff_iff.mpr (by rw [hmatch i]; simp)
    · have hf := Bool.eq_false_iff.mpr hs
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; cases b <;> simp
  have hxor : ∀ a b : Bool, (a ^^ b) = false ↔ a = b := by decide
  simp only [guardFormula, dataZeroFormula, UnboundedFormula.eval_either, UnboundedFormula.eval_all,
    UnboundedFormula.eval_both, UnboundedFormula.eval_neg, UnboundedFormula.eval_agree,
    UnboundedFormula.eval_input, hpat, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', hxor]
  constructor
  · rintro (h | h)
    · exact Or.inl fun i b => by cases b; exact (h i).1; exact (h i).2
    · exact Or.inr fun i b => by cases b; exact (h i).1; exact (h i).2
  · rintro (h | h)
    · exact Or.inl fun i => ⟨h i false, h i true⟩
    · exact Or.inr fun i => ⟨h i false, h i true⟩

theorem targetCircuit_eval {n₀ m₀ r₀ : Nat} (φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀))))
    (v : Transcript (targetIdx n₀ m₀ + r₀)) :
    (targetCircuit φ).eval v = true ↔
      v ⟨guardIdx n₀ m₀, by simp [targetIdx]; omega⟩ = true ∧
      ((v ⟨mIdx n₀ m₀, by simp [targetIdx, guardIdx, mIdx]; omega⟩ = false ∧
          ((∀ (i : Fin (padN n₀)) (b : Bool), v ⟨dIdx n₀ m₀ i.val b, by have := i.isLt; simp [targetIdx, guardIdx, dIdx]; cases b <;> simp <;> omega⟩ = false) ∨
            (v ⟨sIdx, by simp [targetIdx, guardIdx, tagLen, sIdx]⟩ = false ∧
              φ.eval (Fin.append (fun i : Fin n₀ => v ⟨xIdx i.val, by have := le_padN n₀; simp [targetIdx, guardIdx, tagLen, xIdx]; omega⟩)
                (Fin.append (fun j : Fin m₀ => v ⟨yIdx n₀ j.val, by simp [targetIdx, guardIdx, tagLen, yIdx]; omega⟩)
                  (fun z : Fin r₀ => v ⟨targetIdx n₀ m₀ + z.val, by omega⟩))) = true))) ∨
       (v ⟨mIdx n₀ m₀, by simp [targetIdx, guardIdx, mIdx]; omega⟩ = true ∧
          parityPrefix (tagLen n₀ m₀) (by simp [targetIdx, guardIdx]; omega) v = true)) := by
  let C := targetCircuit φ
  let arity := targetIdx n₀ m₀ + r₀
  let k := tagLen n₀ m₀
  let hk : k ≤ arity := by simp [arity, k, targetIdx, guardIdx]; omega
  let vals := C.values v C.gateCount le_rfl
  have hrun := C.values_run v
  have hpar : ∀ g : Nat, (hg : g < k) →
      vals ⟨arity + g, by simp [C, targetCircuit, arity]; omega⟩ = parityPrefix (g + 1) (by omega) v := by
    intro g; induction g with
    | zero =>
      intro hg
      have hge := hrun.2 ⟨0, by simp [C, targetCircuit]⟩
      have hv0 : vals ⟨arity + 0, by simp [C, targetCircuit, arity]⟩ =
          (C.gate ⟨0, by simp [C, targetCircuit]⟩).eval (fun s => vals (s.castLE (by simp [C, targetCircuit]))) := hge
      rw [hv0]
      simp only [C, targetCircuit, parityGate, parityPrefix_succ, parityPrefix_zero, Bool.false_xor]
      exact hrun.1 ⟨0, by omega⟩
    | succ g ih =>
      intro hg
      have hge := hrun.2 ⟨g + 1, by simp [C, targetCircuit]; omega⟩
      have hvg : vals ⟨arity + (g + 1), by simp [C, targetCircuit, arity]; omega⟩ =
          (C.gate ⟨g + 1, by simp [C, targetCircuit]; omega⟩).eval (fun s => vals (s.castLE (by simp [C, targetCircuit]; omega))) := hge
      rw [hvg]
      dsimp only [C, targetCircuit]
      rw [dite_eq_left (show g + 1 < tagLen n₀ m₀ from hg)]
      simp only [parityGate, UnboundedFormula.eval_xor, UnboundedFormula.eval_input]
      rw [parityPrefix_succ]
      refine congrArg₂ Bool.xor ?_ (hrun.1 ⟨g + 1, by omega⟩)
      exact ih (by omega)
  have hout : C.eval v = (C.gate ⟨k, by simp [C, targetCircuit, k]⟩).eval (fun s => vals (s.castLE (by simp [C, targetCircuit, k]))) := by
    have hge := hrun.2 ⟨k, by simp [C, targetCircuit, k]⟩
    have ho : C.output = ⟨arity + k, by simp [C, targetCircuit, arity, k]⟩ := Fin.ext (by simp [C, targetCircuit, arity, k])
    have hev : C.eval v = vals C.output := rfl
    rw [hev, ho]; exact hge
  rw [show (targetCircuit φ).eval v = C.eval v from rfl, hout]
  have hcastEval : (C.gate ⟨k, by simp [C, targetCircuit, k]⟩).eval (fun s => vals (s.castLE (by simp [C, targetCircuit, k]))) =
      let hWire : UnboundedFormula (Fin (arity + k)) := .input ⟨guardIdx n₀ m₀, by simp [arity, targetIdx]; omega⟩
      let mWire : UnboundedFormula (Fin (arity + k)) := .input ⟨mIdx n₀ m₀, by simp [arity, targetIdx, guardIdx, mIdx]; omega⟩
      let sWire : UnboundedFormula (Fin (arity + k)) := .input ⟨sIdx, by simp [arity, targetIdx, guardIdx, tagLen, sIdx]⟩
      let dZero : UnboundedFormula (Fin (arity + k)) := dataZeroFormula n₀ m₀ (arity + k) (by simp [arity, targetIdx]; omega)
      let phi : UnboundedFormula (Fin (arity + k)) := φ.renameInputs (phiRoute n₀ m₀ r₀)
      let parWire : UnboundedFormula (Fin (arity + k)) := .input ⟨arity + (k - 1), by simp [k, tagLen]⟩
      (hWire.both (((UnboundedFormula.neg mWire).both (dZero.either ((UnboundedFormula.neg sWire).both phi))).either
        (mWire.both parWire))).eval (fun s => vals (s.castLE (by simp [C, targetCircuit, arity, k]))) := by
    dsimp only [C, targetCircuit]; rw [dite_eq_right (Nat.lt_irrefl k), cast_eq]
  rw [hcastEval]
  have hinp (idx : Fin arity) : vals ⟨idx.val, by simp [C, targetCircuit, arity]; omega⟩ = v idx :=
    hrun.1 idx
  have hkpos : 0 < k := by have := tagLen_ge n₀ m₀; omega
  have hparLast : vals ⟨arity + (k - 1), by simp [C, targetCircuit, arity, k]⟩ = parityPrefix k hk v := by
    have := hpar (k - 1) (by omega)
    simpa [Nat.sub_add_cancel hkpos] using this
  simp only [dataZeroFormula, UnboundedFormula.eval_both, UnboundedFormula.eval_either,
    UnboundedFormula.eval_neg, UnboundedFormula.eval_input, UnboundedFormula.eval_all,
    UnboundedFormula.rename_inputs_eval, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  have hphiEq : φ.eval (fun a => vals ⟨(phiRoute n₀ m₀ r₀ a).val, by simp [C, targetCircuit]; omega⟩) =
      φ.eval (Fin.append (fun i : Fin n₀ => v ⟨xIdx i.val, by have := le_padN n₀; simp [targetIdx, guardIdx, tagLen, xIdx]; omega⟩)
        (Fin.append (fun j : Fin m₀ => v ⟨yIdx n₀ j.val, by simp [targetIdx, guardIdx, tagLen, yIdx]; omega⟩)
          (fun z : Fin r₀ => v ⟨targetIdx n₀ m₀ + z.val, by omega⟩))) := by
    apply congrArg φ.eval; funext a
    unfold phiRoute; split_ifs with h1 h2
    · rw [hinp ⟨xIdx a.val, by have := le_padN n₀; simp [arity, targetIdx, guardIdx, tagLen, xIdx]; omega⟩]
      simp [Fin.append, Fin.addCases, h1]
    · rw [hinp ⟨yIdx n₀ (a.val - n₀), by simp [arity, targetIdx, guardIdx, tagLen, yIdx]; omega⟩]
      simp [Fin.append, Fin.addCases, h1, show a.val - n₀ < m₀ by omega]
    · rw [hinp ⟨targetIdx n₀ m₀ + (a.val - (n₀ + m₀)), by have := a.isLt; simp [arity]; omega⟩]
      simp [Fin.append, Fin.addCases, h1, show ¬ a.val - n₀ < m₀ by omega, Nat.sub_sub]
  dsimp only [Fin.castLE]
  rw [hparLast]
  change _ ↔ _
  simp only [hphiEq]
  have hh : vals ⟨guardIdx n₀ m₀, by simp only [C, targetCircuit, targetIdx]; omega⟩ = v ⟨guardIdx n₀ m₀, by simp only [targetIdx]; omega⟩ := hinp ⟨guardIdx n₀ m₀, by simp only [arity, targetIdx]; omega⟩
  have hm : vals ⟨mIdx n₀ m₀, by simp only [C, targetCircuit, targetIdx, guardIdx, mIdx]; omega⟩ = v ⟨mIdx n₀ m₀, by simp only [targetIdx, guardIdx, mIdx]; omega⟩ := hinp ⟨mIdx n₀ m₀, by simp only [arity, targetIdx, guardIdx, mIdx]; omega⟩
  have hs : vals ⟨sIdx, by simp only [C, targetCircuit, targetIdx, guardIdx, tagLen, sIdx]; omega⟩ = v ⟨sIdx, by simp only [targetIdx, guardIdx, tagLen, sIdx]; omega⟩ := hinp ⟨sIdx, by simp only [arity, targetIdx, guardIdx, tagLen, sIdx]; omega⟩
  rw [hh, hm, hs]
  constructor
  · rintro ⟨h1, ⟨h2, hd | ⟨h3, h4⟩⟩ | ⟨h2, h3⟩⟩
    · refine ⟨h1, Or.inl ⟨h2, Or.inl fun i b => ?_⟩⟩
      cases b
      · rw [← hinp ⟨dIdx n₀ m₀ i.val false, _⟩]; exact (hd i).1
      · rw [← hinp ⟨dIdx n₀ m₀ i.val true, _⟩]; exact (hd i).2
    · exact ⟨h1, Or.inl ⟨h2, Or.inr ⟨h3, h4⟩⟩⟩
    · exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
  · rintro ⟨h1, ⟨h2, hd | ⟨h3, h4⟩⟩ | ⟨h2, h3⟩⟩
    · refine ⟨h1, Or.inl ⟨h2, Or.inl fun i => ⟨?_, ?_⟩⟩⟩
      · rw [hinp ⟨dIdx n₀ m₀ i.val false, _⟩]; exact hd i false
      · rw [hinp ⟨dIdx n₀ m₀ i.val true, _⟩]; exact hd i true
    · exact ⟨h1, Or.inl ⟨h2, Or.inr ⟨h3, h4⟩⟩⟩
    · exact ⟨h1, Or.inr ⟨h2, h3⟩⟩

/-- Build a transcript for `rawSystem φ` from its explicit `(s, X', Y, J, u, m, D, hBit)` fields. -/
private def mkTr {n₀ m₀ : Nat} (s : Bool) (X' : Transcript (padN n₀)) (Y : Transcript m₀)
    (J : Transcript (logPad n₀)) (u m : Bool) (D : Fin (padN n₀) → Bool → Bool) (hBit : Bool) :
    Transcript (totalQueries n₀ m₀) := fun q =>
  if q.val = sIdx then s
  else if h1 : 1 ≤ q.val ∧ q.val < 1 + padN n₀ then X' ⟨q.val - 1, by omega⟩
  else if h2 : 1 + padN n₀ ≤ q.val ∧ q.val < 1 + padN n₀ + m₀ then Y ⟨q.val - (1 + padN n₀), by omega⟩
  else if h3 : jIdx n₀ m₀ 0 ≤ q.val ∧ q.val < jIdx n₀ m₀ (logPad n₀) then J ⟨q.val - jIdx n₀ m₀ 0, by simp [jIdx] at h3 ⊢; omega⟩
  else if q.val = uIdx n₀ m₀ then u
  else if q.val = mIdx n₀ m₀ then m
  else if h4 : tagLen n₀ m₀ + 1 ≤ q.val ∧ q.val < guardIdx n₀ m₀ then
    D ⟨(q.val - (tagLen n₀ m₀ + 1)) / 2, by simp [guardIdx] at h4; omega⟩ ((q.val - (tagLen n₀ m₀ + 1)) % 2 == 1)
  else if q.val = guardIdx n₀ m₀ then hBit
  else false

private theorem mkTr_s {n₀ m₀ : Nat} (s X' Y J u m D hBit) (h : sIdx < totalQueries n₀ m₀) :
    mkTr (n₀ := n₀) (m₀ := m₀) s X' Y J u m D hBit ⟨sIdx, h⟩ = s := by simp [mkTr]
private theorem mkTr_x {n₀ m₀ : Nat} (s X' Y J u m D hBit) (i : Fin (padN n₀)) (h : xIdx i.val < totalQueries n₀ m₀) :
    mkTr (n₀ := n₀) (m₀ := m₀) s X' Y J u m D hBit ⟨xIdx i.val, h⟩ = X' i := by
  simp [mkTr, sIdx, xIdx, i.isLt]
private theorem mkTr_y {n₀ m₀ : Nat} (s X' Y J u m D hBit) (j : Fin m₀) (h : yIdx n₀ j.val < totalQueries n₀ m₀) :
    mkTr (n₀ := n₀) (m₀ := m₀) s X' Y J u m D hBit ⟨yIdx n₀ j.val, h⟩ = Y j := by
  simp [mkTr, sIdx, yIdx, j.isLt, show ¬ 1 + padN n₀ + j.val < 1 + padN n₀ by omega]
private theorem mkTr_j {n₀ m₀ : Nat} (s X' Y J u m D hBit) (r : Fin (logPad n₀)) (h : jIdx n₀ m₀ r.val < totalQueries n₀ m₀) :
    mkTr (n₀ := n₀) (m₀ := m₀) s X' Y J u m D hBit ⟨jIdx n₀ m₀ r.val, h⟩ = J r := by
  simp [mkTr, sIdx, jIdx, r.isLt, show ¬ 1 + padN n₀ + m₀ + r.val < 1 + padN n₀ by omega,
    show ¬ 1 + padN n₀ + m₀ + r.val < 1 + padN n₀ + m₀ by omega]
private theorem mkTr_u {n₀ m₀ : Nat} (s X' Y J u m D hBit) (h : uIdx n₀ m₀ < totalQueries n₀ m₀) :
    mkTr (n₀ := n₀) (m₀ := m₀) s X' Y J u m D hBit ⟨uIdx n₀ m₀, h⟩ = u := by
  simp only [mkTr, sIdx, uIdx, jIdx, tagLen]; split_ifs <;> first | rfl | omega
private theorem mkTr_m {n₀ m₀ : Nat} (s X' Y J u m D hBit) (h : mIdx n₀ m₀ < totalQueries n₀ m₀) :
    mkTr (n₀ := n₀) (m₀ := m₀) s X' Y J u m D hBit ⟨mIdx n₀ m₀, h⟩ = m := by
  simp only [mkTr, sIdx, uIdx, mIdx, jIdx, tagLen, guardIdx]
  rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left True.intro]
private theorem mkTr_d {n₀ m₀ : Nat} (s X' Y J u m D hBit) (i : Fin (padN n₀)) (b : Bool)
    (h : dIdx n₀ m₀ i.val b < totalQueries n₀ m₀) :
    mkTr (n₀ := n₀) (m₀ := m₀) s X' Y J u m D hBit ⟨dIdx n₀ m₀ i.val b, h⟩ = D i b := by
  have hb : b.toNat < 2 := by cases b <;> decide
  have hi : i.val < padN n₀ := i.isLt
  have h1 : (2 * i.val + b.toNat) / 2 = i.val := by omega
  have h2 : ((2 * i.val + b.toNat) % 2 == 1) = b := by cases b <;> simp
  let qv := dIdx n₀ m₀ i.val b
  have hqv : qv = 1 + padN n₀ + m₀ + logPad n₀ + 1 + 1 + 2 * i.val + b.toNat := by simp [qv, dIdx, tagLen]
  have c0 : ¬ qv = 0 := by omega
  have c1 : ¬ (1 ≤ qv ∧ qv < 1 + padN n₀) := by omega
  have c2 : ¬ (1 + padN n₀ ≤ qv ∧ qv < 1 + padN n₀ + m₀) := by omega
  have c3 : ¬ (jIdx n₀ m₀ 0 ≤ qv ∧ qv < jIdx n₀ m₀ (logPad n₀)) := by simp [jIdx]; omega
  have c4 : ¬ qv = uIdx n₀ m₀ := by simp [uIdx]; omega
  have c5 : ¬ qv = mIdx n₀ m₀ := by simp [mIdx, tagLen]; omega
  have c6 : tagLen n₀ m₀ + 1 ≤ qv ∧ qv < guardIdx n₀ m₀ := by simp [tagLen, guardIdx]; omega
  change (if qv = 0 then s
    else if h1 : 1 ≤ qv ∧ qv < 1 + padN n₀ then _
    else if h2 : 1 + padN n₀ ≤ qv ∧ qv < 1 + padN n₀ + m₀ then _
    else if h3 : jIdx n₀ m₀ 0 ≤ qv ∧ qv < jIdx n₀ m₀ (logPad n₀) then _
    else if qv = uIdx n₀ m₀ then _
    else if qv = mIdx n₀ m₀ then _
    else if h4 : tagLen n₀ m₀ + 1 ≤ qv ∧ qv < guardIdx n₀ m₀ then
      D ⟨(qv - (tagLen n₀ m₀ + 1)) / 2, _⟩ ((qv - (tagLen n₀ m₀ + 1)) % 2 == 1)
    else _) = D i b
  simp only [c0, c1, c2, c3, c4, c5, c6, and_self, ↓reduceIte, ↓reduceDIte]
  have hs : qv - (tagLen n₀ m₀ + 1) = 2 * i.val + b.toNat := by simp [qv, dIdx]; omega
  simp only [hs, h1, h2]
private theorem mkTr_h {n₀ m₀ : Nat} (s X' Y J u m D hBit) (h : guardIdx n₀ m₀ < totalQueries n₀ m₀) :
    mkTr (n₀ := n₀) (m₀ := m₀) s X' Y J u m D hBit ⟨guardIdx n₀ m₀, h⟩ = hBit := by
  simp only [mkTr, guardIdx, mIdx, uIdx, jIdx, tagLen, sIdx]; split_ifs <;> first | rfl | omega

private theorem rawSystem_guard_iff {n₀ m₀ r₀ : Nat}
    (φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀))))
    (s X' Y J u m D hBit) :
    (rawSystem φ).system ⟨guardIdx n₀ m₀, by simp [rawSystem, totalQueries, targetIdx]⟩
      (history (mkTr s X' Y J u m D hBit) ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩) ↔
      (∀ i b, D i b = false) ∨ (∀ i b, D i b = patternBit s X' J i b) := by
  let H : Fin (totalQueries n₀ m₀) := ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩
  have hHv : H.val = guardIdx n₀ m₀ := rfl
  have hpref (w : Transcript r₀) (idx : Nat) (hi : idx < guardIdx n₀ m₀) :
      Fin.append (history (mkTr s X' Y J u m D hBit) H) w ⟨idx, by omega⟩ =
        mkTr s X' Y J u m D hBit ⟨idx, hi.trans H.isLt⟩ := by
    have heq : (⟨idx, by omega⟩ : Fin (H.val + r₀)) = Fin.castAdd r₀ ⟨idx, hi⟩ := Fin.ext rfl
    rw [heq, Fin.append_left]; rfl
  have hs (w : Transcript r₀) : Fin.append (history (mkTr s X' Y J u m D hBit) H) w ⟨sIdx, by simp [hHv, guardIdx, tagLen, sIdx]⟩ = s :=
    (hpref w sIdx (by simp [guardIdx, tagLen, sIdx])).trans (mkTr_s _ _ _ _ _ _ _ _ _)
  have hx (w : Transcript r₀) : (fun i : Fin (padN n₀) =>
      Fin.append (history (mkTr s X' Y J u m D hBit) H) w ⟨xIdx i.val, by simp [hHv, guardIdx, tagLen, xIdx]; omega⟩) = X' :=
    funext fun i => (hpref w (xIdx i.val) (by simp [guardIdx, tagLen, xIdx]; omega)).trans (mkTr_x _ _ _ _ _ _ _ _ i _)
  have hj (w : Transcript r₀) : (fun r : Fin (logPad n₀) =>
      Fin.append (history (mkTr s X' Y J u m D hBit) H) w ⟨jIdx n₀ m₀ r.val, by simp [hHv, guardIdx, tagLen, jIdx]; omega⟩) = J :=
    funext fun r => (hpref w (jIdx n₀ m₀ r.val) (by simp [guardIdx, tagLen, jIdx]; omega)).trans (mkTr_j _ _ _ _ _ _ _ _ r _)
  have hd (w : Transcript r₀) (i : Fin (padN n₀)) (b : Bool) :
      Fin.append (history (mkTr s X' Y J u m D hBit) H) w ⟨dIdx n₀ m₀ i.val b, by have := i.isLt; simp [hHv, guardIdx, dIdx]; cases b <;> simp <;> omega⟩ = D i b :=
    (hpref w (dIdx n₀ m₀ i.val b) (by have := i.isLt; simp [guardIdx, dIdx]; cases b <;> simp; omega)).trans (mkTr_d _ _ _ _ _ _ _ _ i b _)
  simp only [RawSystem.system, rawSystem, ↓reduceDIte, eval_cast_circuit, BooleanCircuit.eval_ofFormula, guardFormula_eval]
  change (∃ w : Transcript r₀,
    (∀ (i : Fin (padN n₀)) (b : Bool), Fin.append (history (mkTr s X' Y J u m D hBit) H) w ⟨dIdx n₀ m₀ i.val b, _⟩ = false) ∨
    (∀ (i : Fin (padN n₀)) (b : Bool), Fin.append (history (mkTr s X' Y J u m D hBit) H) w ⟨dIdx n₀ m₀ i.val b, _⟩ =
      patternBit (Fin.append (history (mkTr s X' Y J u m D hBit) H) w ⟨sIdx, _⟩)
        (fun i => Fin.append (history (mkTr s X' Y J u m D hBit) H) w ⟨xIdx i.val, _⟩)
        (fun r => Fin.append (history (mkTr s X' Y J u m D hBit) H) w ⟨jIdx n₀ m₀ r.val, _⟩) i b)) ↔ _
  simp only [hs, hx, hj, hd, exists_const]

private theorem rawSystem_target_iff {n₀ m₀ r₀ : Nat}
    (φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀))))
    (s X' Y J u m D hBit) :
    (rawSystem φ).system ⟨targetIdx n₀ m₀, by simp [rawSystem, totalQueries]⟩
      (history (mkTr s X' Y J u m D hBit) ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩) ↔
      hBit = true ∧
      ((m = false ∧ ((∀ i b, D i b = false) ∨
        (s = false ∧ ∃ Z : Transcript r₀, φ.eval (Fin.append (fun i : Fin n₀ => X' ⟨i.val, i.isLt.trans_le (le_padN n₀)⟩)
          (Fin.append Y Z)) = true))) ∨
       (m = true ∧ parityPrefix (tagLen n₀ m₀) (by simp [totalQueries, targetIdx, guardIdx]; omega)
          (mkTr s X' Y J u m D hBit) = true)) := by
  let T : Fin (totalQueries n₀ m₀) := ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩
  have hTv : T.val = targetIdx n₀ m₀ := rfl
  have hneq : targetIdx n₀ m₀ ≠ guardIdx n₀ m₀ := by simp [targetIdx]
  have hpref (w : Transcript r₀) (idx : Nat) (hi : idx < targetIdx n₀ m₀) :
      Fin.append (history (mkTr s X' Y J u m D hBit) T) w ⟨idx, by omega⟩ =
        mkTr s X' Y J u m D hBit ⟨idx, hi.trans T.isLt⟩ := by
    have heq : (⟨idx, by omega⟩ : Fin (T.val + r₀)) = Fin.castAdd r₀ ⟨idx, hi⟩ := Fin.ext rfl
    rw [heq, Fin.append_left]; rfl
  have hsuf (w : Transcript r₀) (z : Fin r₀) :
      Fin.append (history (mkTr s X' Y J u m D hBit) T) w ⟨targetIdx n₀ m₀ + z.val, by have := z.isLt; omega⟩ = w z := by
    have heq : (⟨targetIdx n₀ m₀ + z.val, by have := z.isLt; omega⟩ : Fin (T.val + r₀)) = Fin.natAdd T.val z := Fin.ext rfl
    rw [heq, Fin.append_right]
  have hpar (w : Transcript r₀) :
      parityPrefix (tagLen n₀ m₀) (by simp [hTv, targetIdx, guardIdx]; omega) (Fin.append (history (mkTr s X' Y J u m D hBit) T) w) =
        parityPrefix (tagLen n₀ m₀) (by simp [totalQueries, targetIdx, guardIdx]; omega) (mkTr s X' Y J u m D hBit) := by
    have haux : ∀ k (hk1 : k ≤ T.val + r₀) (hk2 : k ≤ totalQueries n₀ m₀), k ≤ targetIdx n₀ m₀ →
        parityPrefix k hk1 (Fin.append (history (mkTr s X' Y J u m D hBit) T) w) =
          parityPrefix k hk2 (mkTr s X' Y J u m D hBit) := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro hk1 hk2 hkt
        rw [parityPrefix_succ, parityPrefix_succ, ih _ _ (by omega), hpref w k (by omega)]
    exact haux _ _ _ (by simp [targetIdx, guardIdx]; omega)
  simp only [RawSystem.system, rawSystem, hneq, ↓reduceDIte, eval_cast_circuit]
  have hfnEq (w : Transcript r₀) :
      (fun i : Fin (targetIdx n₀ m₀ + r₀) => Fin.append (history (mkTr s X' Y J u m D hBit) T) w
        (Fin.cast rfl i)) = Fin.append (history (mkTr s X' Y J u m D hBit) T) w := rfl
  change (∃ w : Transcript r₀, (targetCircuit φ).eval (Fin.append (history (mkTr s X' Y J u m D hBit) T) w) = true) ↔ _
  simp_rw [targetCircuit_eval]
  have hd_le (i : Fin (padN n₀)) (b : Bool) : dIdx n₀ m₀ i.val b < targetIdx n₀ m₀ := by
    have := i.isLt; simp [targetIdx, guardIdx, dIdx]; cases b <;> simp
  have hphi_rw (Z : Transcript r₀) :
      (Fin.append (fun i : Fin n₀ => Fin.append (history (mkTr s X' Y J u m D hBit) T) Z ⟨xIdx i.val, by have := le_padN n₀; have := i.isLt; simp [hTv, targetIdx, guardIdx, tagLen, xIdx]; omega⟩)
        (Fin.append (fun j : Fin m₀ => Fin.append (history (mkTr s X' Y J u m D hBit) T) Z ⟨yIdx n₀ j.val, by have := j.isLt; simp [hTv, targetIdx, guardIdx, tagLen, yIdx]; omega⟩)
          (fun z : Fin r₀ => Fin.append (history (mkTr s X' Y J u m D hBit) T) Z ⟨targetIdx n₀ m₀ + z.val, by have := z.isLt; omega⟩))) =
      Fin.append (fun i : Fin n₀ => X' ⟨i.val, i.isLt.trans_le (le_padN n₀)⟩) (Fin.append Y Z) := by
    funext a; by_cases h1 : a.val < n₀
    · have hlt : a.val < padN n₀ := h1.trans_le (le_padN n₀)
      have ha : a = Fin.castAdd (m₀ + r₀) ⟨a.val, h1⟩ := Fin.ext rfl
      rw [ha, Fin.append_left, Fin.append_left, hpref Z _ (by simp [targetIdx, guardIdx, tagLen, xIdx]; omega)]
      exact mkTr_x _ _ _ _ _ _ _ _ ⟨a.val, hlt⟩ _
    · by_cases h2 : a.val - n₀ < m₀
      · have ha : a = Fin.natAdd n₀ (Fin.castAdd r₀ ⟨a.val - n₀, h2⟩) := Fin.ext (by simp; omega)
        rw [ha, Fin.append_right, Fin.append_left, Fin.append_right, Fin.append_left,
          hpref Z _ (by simp [targetIdx, guardIdx, tagLen, yIdx]; omega)]
        exact mkTr_y _ _ _ _ _ _ _ _ ⟨a.val - n₀, h2⟩ _
      · have h3 : a.val - n₀ - m₀ < r₀ := by have := a.isLt; omega
        have ha : a = Fin.natAdd n₀ (Fin.natAdd m₀ ⟨a.val - n₀ - m₀, h3⟩) := Fin.ext (by simp; omega)
        rw [ha, Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]
        exact hsuf Z ⟨a.val - n₀ - m₀, h3⟩
  constructor
  · rintro ⟨Z, hh, hmid⟩
    rw [hpref Z _ (by simp [targetIdx]), mkTr_h] at hh
    refine ⟨hh, ?_⟩
    rcases hmid with ⟨hm, hd | ⟨hs, hp⟩⟩ | ⟨hm, hp⟩
    · rw [hpref Z _ (by simp [targetIdx, guardIdx, mIdx]; omega), mkTr_m] at hm
      refine Or.inl ⟨hm, Or.inl fun i b => ?_⟩
      simpa [hpref Z _ (hd_le i b), mkTr_d] using hd i b
    · rw [hpref Z _ (by simp [targetIdx, guardIdx, mIdx]; omega), mkTr_m] at hm
      rw [hpref Z _ (by simp [targetIdx, guardIdx, tagLen, sIdx]), mkTr_s] at hs
      refine Or.inl ⟨hm, Or.inr ⟨hs, Z, ?_⟩⟩
      rwa [hphi_rw Z] at hp
    · rw [hpref Z _ (by simp [targetIdx, guardIdx, mIdx]; omega), mkTr_m] at hm
      rw [hpar Z] at hp
      exact Or.inr ⟨hm, hp⟩
  · rintro ⟨hh, ⟨hm, hd | ⟨hs, Z, hp⟩⟩ | ⟨hm, hp⟩⟩
    · refine ⟨fun _ => false, ?_, Or.inl ⟨?_, Or.inl fun i b => ?_⟩⟩
      · rw [hpref _ _ (by simp [targetIdx]), mkTr_h]; exact hh
      · rw [hpref _ _ (by simp [targetIdx, guardIdx, mIdx]; omega), mkTr_m]; exact hm
      · rw [hpref _ _ (hd_le i b), mkTr_d]; exact hd i b
    · refine ⟨Z, ?_, Or.inl ⟨?_, Or.inr ⟨?_, ?_⟩⟩⟩
      · rw [hpref _ _ (by simp [targetIdx]), mkTr_h]; exact hh
      · rw [hpref _ _ (by simp [targetIdx, guardIdx, mIdx]; omega), mkTr_m]; exact hm
      · rw [hpref _ _ (by simp [targetIdx, guardIdx, tagLen, sIdx]), mkTr_s]; exact hs
      · rwa [hphi_rw Z]
    · refine ⟨fun _ => false, ?_, Or.inr ⟨?_, ?_⟩⟩
      · rw [hpref _ _ (by simp [targetIdx]), mkTr_h]; exact hh
      · rw [hpref _ _ (by simp [targetIdx, guardIdx, mIdx]; omega), mkTr_m]; exact hm
      · rw [hpar]; exact hp

private theorem certifiedBefore_guard {n₀ m₀ r₀ : Nat}
    (φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))) (x : Transcript (totalQueries n₀ m₀)) :
    CertifiedBefore (rawSystem φ).system x (guardIdx n₀ m₀) := by
  intro j hj _
  refine ⟨fun _ => false, ?_⟩
  simp [rawSystem, show j.val ≠ guardIdx n₀ m₀ by omega,
    show j.val ≠ targetIdx n₀ m₀ by simp [targetIdx]; omega, BooleanCircuit.eval_constant]

private theorem certifiedBefore_target {n₀ m₀ r₀ : Nat}
    (φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))) (s X' Y J u m D hBit)
    (hh : hBit = true → (∀ i b, D i b = false) ∨ (∀ i b, D i b = patternBit s X' J i b)) :
    CertifiedBefore (rawSystem φ).system (mkTr s X' Y J u m D hBit) (targetIdx n₀ m₀) := by
  intro j hj hxj
  by_cases hlt : j.val < guardIdx n₀ m₀
  · exact certifiedBefore_guard φ _ j hlt hxj
  · have hje : j = ⟨guardIdx n₀ m₀, by simp [rawSystem, totalQueries, targetIdx]⟩ :=
      Fin.ext (by have : j.val < targetIdx n₀ m₀ := hj; simp [targetIdx] at this ⊢; omega)
    subst hje
    have hxh : mkTr (n₀ := n₀) (m₀ := m₀) s X' Y J u m D hBit ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ = true := hxj
    exact (rawSystem_guard_iff φ s X' Y J u m D hBit).mpr (hh ((mkTr_h s X' Y J u m D hBit _).symm.trans hxh))

private theorem decompose_transcript {n₀ m₀ : Nat} (x : Transcript (totalQueries n₀ m₀)) :
    ∀ k : Fin (totalQueries n₀ m₀), k.val < targetIdx n₀ m₀ →
      x k = mkTr (x ⟨sIdx, by simp [totalQueries, targetIdx, guardIdx, tagLen, sIdx]⟩)
        (fun i => x ⟨xIdx i.val, by simp [totalQueries, targetIdx, guardIdx, tagLen, xIdx]; omega⟩)
        (fun j => x ⟨yIdx n₀ j.val, by simp [totalQueries, targetIdx, guardIdx, tagLen, yIdx]; omega⟩)
        (fun r => x ⟨jIdx n₀ m₀ r.val, by simp [totalQueries, targetIdx, guardIdx, tagLen, jIdx]; omega⟩)
        (x ⟨uIdx n₀ m₀, by simp [totalQueries, targetIdx, guardIdx, tagLen, uIdx]; omega⟩)
        (x ⟨mIdx n₀ m₀, by simp [totalQueries, targetIdx, guardIdx, mIdx]; omega⟩)
        (fun i b => x ⟨dIdx n₀ m₀ i.val b, by have := i.isLt; simp [totalQueries, targetIdx, guardIdx, dIdx]; cases b <;> simp; omega⟩)
        (x ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩) k := by
  intro k hk
  simp only [mkTr, sIdx, xIdx, yIdx, jIdx, uIdx, mIdx, dIdx, tagLen, guardIdx, targetIdx] at hk ⊢
  by_cases h0 : k.val = 0
  · simp only [h0, ↓reduceIte]; exact congrArg x (Fin.ext (by simp [h0]))
  simp only [h0, ↓reduceIte]
  by_cases h1 : 1 ≤ k.val ∧ k.val < 1 + padN n₀
  · simp only [h1, and_self, ↓reduceDIte]; exact congrArg x (Fin.ext (by simp; omega))
  simp only [h1, ↓reduceDIte]
  by_cases h2 : 1 + padN n₀ ≤ k.val ∧ k.val < 1 + padN n₀ + m₀
  · simp only [h2, and_self, ↓reduceDIte]; exact congrArg x (Fin.ext (by simp; omega))
  simp only [h2, ↓reduceDIte]
  by_cases h3 : 1 + padN n₀ + m₀ + 0 ≤ k.val ∧ k.val < 1 + padN n₀ + m₀ + logPad n₀
  · simp only [h3, and_self, ↓reduceDIte]; exact congrArg x (Fin.ext (by simp; omega))
  simp only [h3, ↓reduceDIte]
  by_cases h4 : k.val = 1 + padN n₀ + m₀ + logPad n₀
  · simp only [h4, ↓reduceIte]; exact congrArg x (Fin.ext (by simp [h4]))
  simp only [h4, ↓reduceIte]
  by_cases h5 : k.val = 1 + padN n₀ + m₀ + logPad n₀ + 1
  · simp only [h5, ↓reduceIte]; exact congrArg x (Fin.ext (by simp [h5]))
  simp only [h5, ↓reduceIte]
  by_cases h6 : 1 + padN n₀ + m₀ + logPad n₀ + 1 + 1 ≤ k.val ∧ k.val < 1 + padN n₀ + m₀ + logPad n₀ + 1 + 1 + 2 * padN n₀
  · simp only [h6, and_self, ↓reduceDIte]
    exact congrArg x (Fin.ext (by
      have : ∀ t : Nat, 2 * (t / 2) + (t % 2 == 1).toNat = t := fun t => by rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega
      have := this (k.val - (1 + padN n₀ + m₀ + logPad n₀ + 1 + 1)); simp; omega))
  simp only [h6, ↓reduceDIte]
  have h7 : k.val = 1 + padN n₀ + m₀ + logPad n₀ + 1 + 1 + 2 * padN n₀ := by omega
  simp only [h7, ↓reduceIte]; exact congrArg x (Fin.ext (by simp [h7]))

private theorem pattern_nonzero {n₀ : Nat} (s : Bool) (X' : Transcript (padN n₀)) (J : Transcript (logPad n₀)) :
    ∃ i b, patternBit s X' J i b = true := by
  cases s with
  | true => exact ⟨⟨binaryValue J, binary_bound J⟩, false, by simp [patternBit]⟩
  | false =>
    let i0 : Fin (padN n₀) := ⟨0, by have := padN_ge_two n₀; omega⟩
    exact ⟨i0, !X' i0, by simp [patternBit]⟩

private theorem force_single_sign {q : Nat} {F : System q} {G : Signs q}
    (hRV : RelativeValid G.graph F) (i : Fin q) (j : Fin i.val)
    (x y : Transcript q) (hx : CertifiedBefore F x i.val) (hy : CertifiedBefore F y i.val)
    (hfx : F i (history x i)) (hfy : ¬ F i (history y i))
    (hsame : ∀ k : Fin i.val, k ≠ j → history x i k = history y i k)
    (hxj : history x i j = true) (hyj : history y i j = false) :
    G.positive i j = true := by
  by_contra h
  apply hfy (hRV i x y hx hy (fun k => ?_) hfx)
  by_cases hk : k = j
  · subst hk; exact ⟨fun hp => (h hp).elim, fun _ hy' => Bool.noConfusion (hyj.symm.trans hy')⟩
  · exact ⟨fun _ hp => (hsame k hk) ▸ hp, fun _ hq => (hsame k hk).symm ▸ hq⟩

private theorem force_single_neg {q : Nat} {F : System q} {G : Signs q}
    (hRV : RelativeValid G.graph F) (i : Fin q) (j : Fin i.val)
    (x y : Transcript q) (hx : CertifiedBefore F x i.val) (hy : CertifiedBefore F y i.val)
    (hfx : F i (history x i)) (hfy : ¬ F i (history y i))
    (hsame : ∀ k : Fin i.val, k ≠ j → history x i k = history y i k)
    (hxj : history x i j = false) (hyj : history y i j = true) :
    G.negative i j = true := by
  by_contra h
  apply hfy (hRV i x y hx hy (fun k => ?_) hfx)
  by_cases hk : k = j
  · subst hk; exact ⟨fun _ hx' => Bool.noConfusion (hxj.symm.trans hx'), fun hn => (h hn).elim⟩
  · exact ⟨fun _ hp => (hsame k hk) ▸ hp, fun _ hq => (hsame k hk).symm ▸ hq⟩

private theorem force_guard_from_pattern {n₀ m₀ r₀ : Nat}
    {φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))} {G : Signs (totalQueries n₀ m₀)}
    (hRV : RelativeValid G.graph (rawSystem φ).system)
    (j : Fin (guardIdx n₀ m₀))
    (s0 s1 : Bool) (X0 X1 : Transcript (padN n₀)) (J0 J1 : Transcript (logPad n₀))
    (hsame : ∀ (D : Fin (padN n₀) → Bool → Bool) (k : Fin (guardIdx n₀ m₀)), k ≠ j →
      history (mkTr (n₀ := n₀) (m₀ := m₀) s0 X0 (fun _ => false) J0 false false D false) ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ k =
      history (mkTr (n₀ := n₀) (m₀ := m₀) s1 X1 (fun _ => false) J1 false false D false) ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ k)
    (hj0 : ∀ (D : Fin (padN n₀) → Bool → Bool), history (mkTr (n₀ := n₀) (m₀ := m₀) s0 X0 (fun _ => false) J0 false false D false) ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ j = false)
    (hj1 : ∀ (D : Fin (padN n₀) → Bool → Bool), history (mkTr (n₀ := n₀) (m₀ := m₀) s1 X1 (fun _ => false) J1 false false D false) ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ j = true)
    (hdiff : ∃ i b, patternBit s0 X0 J0 i b ≠ patternBit s1 X1 J1 i b) :
    G.positive ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ j = true ∧
    G.negative ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ j = true := by
  let H : Fin (totalQueries n₀ m₀) := ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩
  obtain ⟨i, b, hne⟩ := hdiff
  obtain ⟨i0, b0, hnz0⟩ := pattern_nonzero s0 X0 J0
  obtain ⟨i1, b1, hnz1⟩ := pattern_nonzero s1 X1 J1
  constructor
  · exact force_single_sign hRV H j
      (mkTr s1 X1 (fun _ => false) J1 false false (patternBit s1 X1 J1) false)
      (mkTr s0 X0 (fun _ => false) J0 false false (patternBit s1 X1 J1) false)
      (certifiedBefore_guard φ _) (certifiedBefore_guard φ _)
      ((rawSystem_guard_iff φ _ _ _ _ _ _ _ _).mpr (Or.inr fun _ _ => rfl))
      (fun h => by
        rcases (rawSystem_guard_iff φ _ _ _ _ _ _ _ _).mp h with hz | he
        · rw [hz i1 b1] at hnz1; cases hnz1
        · exact hne (he i b).symm)
      (fun k hk => (hsame _ k hk).symm) (hj1 _) (hj0 _)
  · exact force_single_neg hRV H j
      (mkTr s0 X0 (fun _ => false) J0 false false (patternBit s0 X0 J0) false)
      (mkTr s1 X1 (fun _ => false) J1 false false (patternBit s0 X0 J0) false)
      (certifiedBefore_guard φ _) (certifiedBefore_guard φ _)
      ((rawSystem_guard_iff φ _ _ _ _ _ _ _ _).mpr (Or.inr fun _ _ => rfl))
      (fun h => by
        rcases (rawSystem_guard_iff φ _ _ _ _ _ _ _ _).mp h with hz | he
        · rw [hz i0 b0] at hnz0; cases hnz0
        · exact hne (he i b))
      (hsame _) (hj0 _) (hj1 _)

/-- Part A: every guard dependency in `isGuardDep` requires both `+` and `-` signs into `H`. -/
theorem e6_guard_signs_forced {n₀ m₀ r₀ : Nat}
    {φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))} {G : Signs (totalQueries n₀ m₀)}
    (hRV : RelativeValid G.graph (rawSystem φ).system)
    (j : Fin (guardIdx n₀ m₀)) (hj : isGuardDep n₀ m₀ j.val = true) :
    G.positive ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ j = true ∧
    G.negative ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ j = true := by
  let H : Fin (totalQueries n₀ m₀) := ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩
  simp only [isGuardDep, decide_eq_true_eq] at hj
  rcases hj with hs | ⟨hx1, hx2⟩ | ⟨hj1, hj2⟩ | ⟨hd1, hd2⟩
  · -- `s`
    refine force_guard_from_pattern hRV j false true (fun _ => false) (fun _ => false)
      (fun _ => false) (fun _ => false)
      (fun D k hk => by simp only [history, mkTr]; rw [ite_eq_right (show k.val ≠ sIdx from fun e => hk (Fin.ext (e.trans hs.symm))), ite_eq_right (show k.val ≠ sIdx from fun e => hk (Fin.ext (e.trans hs.symm)))])
      (fun D => by
        have hje : (⟨j.val, j.isLt.trans H.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨sIdx, by simp [totalQueries, targetIdx, guardIdx, tagLen, sIdx]⟩ := Fin.ext hs
        change mkTr (n₀ := n₀) (m₀ := m₀) false _ _ _ _ _ D false ⟨j.val, j.isLt.trans H.isLt⟩ = false
        rw [hje]; exact mkTr_s _ _ _ _ _ _ _ _ _)
      (fun D => by
        have hje : (⟨j.val, j.isLt.trans H.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨sIdx, by simp [totalQueries, targetIdx, guardIdx, tagLen, sIdx]⟩ := Fin.ext hs
        change mkTr (n₀ := n₀) (m₀ := m₀) true _ _ _ _ _ D false ⟨j.val, j.isLt.trans H.isLt⟩ = true
        rw [hje]; exact mkTr_s _ _ _ _ _ _ _ _ _)
      ⟨⟨0, by have := padN_ge_two n₀; omega⟩, false, by
        have hbz : binaryValue (fun _ : Fin (logPad n₀) => false) = 0 := by
          have h1 := binaryValue_encode (logPad n₀) 0
          rw [Nat.zero_mod] at h1
          rwa [show binaryTranscript (logPad n₀) 0 = fun _ => false from funext fun a => by simpa [zeroTranscript] using congrFun (binaryTranscript_zero (logPad n₀)) a] at h1
        simp [patternBit, hbz]⟩
  · -- `X'_i`
    let i : Fin (padN n₀) := ⟨j.val - 1, by omega⟩
    let X0 : Transcript (padN n₀) := fun _ => false
    let X1 : Transcript (padN n₀) := fun a => decide (a = i)
    refine force_guard_from_pattern hRV j false false X0 X1 (fun _ => false) (fun _ => false)
      (fun D k hk => by
        simp only [history, mkTr]
        split_ifs with c0 c1
        · rfl
        · symm; simp only [X0, X1, decide_eq_false_iff_not, i, Fin.ext_iff]; intro e; exact hk (Fin.ext (by omega))
        all_goals rfl)
      (fun D => by
        have hje : (⟨j.val, j.isLt.trans H.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨xIdx i.val, by simp [totalQueries, targetIdx, guardIdx, tagLen, xIdx]; omega⟩ :=
          Fin.ext (by simp [xIdx, i]; omega)
        change mkTr false X0 _ _ _ _ D false ⟨j.val, _⟩ = false
        rw [hje, mkTr_x])
      (fun D => by
        have hje : (⟨j.val, j.isLt.trans H.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨xIdx i.val, by simp [totalQueries, targetIdx, guardIdx, tagLen, xIdx]; omega⟩ :=
          Fin.ext (by simp [xIdx, i]; omega)
        change mkTr false X1 _ _ _ _ D false ⟨j.val, _⟩ = true
        rw [hje, mkTr_x]; simp [X1])
      ⟨i, false, by simp [patternBit, X0, X1]⟩
  · -- `J_r`
    let r : Fin (logPad n₀) := ⟨j.val - jIdx n₀ m₀ 0, by simp [jIdx] at hj1 hj2 ⊢; omega⟩
    let J0 : Transcript (logPad n₀) := fun _ => false
    let J1 : Transcript (logPad n₀) := fun a => decide (a = r)
    have hJne : binaryValue J0 ≠ binaryValue J1 := fun e => by
      have := congrFun (binaryValue_injective e) r; simp [J0, J1] at this
    refine force_guard_from_pattern hRV j true true (fun _ => false) (fun _ => false) J0 J1
      (fun D k hk => by
        simp only [history, mkTr]
        split_ifs with c0 c1 c2 c3
        · rfl
        · rfl
        · rfl
        · symm; simp only [J0, J1, decide_eq_false_iff_not, r, Fin.ext_iff]; intro e; exact hk (Fin.ext (by omega))
        all_goals rfl)
      (fun D => by
        have hje : (⟨j.val, j.isLt.trans H.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨jIdx n₀ m₀ r.val, by simp [totalQueries, targetIdx, guardIdx, tagLen, jIdx]; omega⟩ :=
          Fin.ext (by simp only [jIdx, r]; simp only [jIdx] at hj1; omega)
        change mkTr true _ _ J0 _ _ D false ⟨j.val, _⟩ = false
        rw [hje, mkTr_j])
      (fun D => by
        have hje : (⟨j.val, j.isLt.trans H.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨jIdx n₀ m₀ r.val, by simp [totalQueries, targetIdx, guardIdx, tagLen, jIdx]; omega⟩ :=
          Fin.ext (by simp only [jIdx, r]; simp only [jIdx] at hj1; omega)
        change mkTr true _ _ J1 _ _ D false ⟨j.val, _⟩ = true
        rw [hje, mkTr_j]; simp [J1])
      ⟨⟨binaryValue J0, binary_bound J0⟩, false, by simp [patternBit, hJne.symm]⟩
  · -- `D_{i, b}`
    let off := j.val - (tagLen n₀ m₀ + 1)
    let i : Fin (padN n₀) := ⟨off / 2, by simp [off, guardIdx] at hd1 hd2 ⊢; omega⟩
    let b : Bool := (off % 2 == 1)
    have hjd : j.val = dIdx n₀ m₀ i.val b := by
      simp only [dIdx, i, b, off]
      have : ∀ t : Nat, 2 * (t / 2) + (t % 2 == 1).toNat = t := fun t => by rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega
      have := this (j.val - (tagLen n₀ m₀ + 1)); omega
    let J := binaryTranscript (logPad n₀) i.val
    have hJv : binaryValue J = i.val := by
      simp [J, binaryValue_encode, Nat.mod_eq_of_lt (show i.val < 2 ^ logPad n₀ from i.isLt)]
    have hsameD (D0 D1 : Fin (padN n₀) → Bool → Bool)
        (h : ∀ i' b', (i' ≠ i ∨ b' ≠ b) → D0 i' b' = D1 i' b') (k : Fin (guardIdx n₀ m₀)) (hk : k ≠ j) :
        history (mkTr (n₀ := n₀) (m₀ := m₀) true (fun _ => false) (fun _ => false) J false false D0 false) H k =
        history (mkTr (n₀ := n₀) (m₀ := m₀) true (fun _ => false) (fun _ => false) J false false D1 false) H k := by
      dsimp only [history, mkTr]
      by_cases c0 : k.val = sIdx
      · simp only [c0, ↓reduceIte]
      rw [ite_eq_right c0, ite_eq_right c0]
      by_cases c1 : 1 ≤ k.val ∧ k.val < 1 + padN n₀
      · simp only [c1, and_self, ↓reduceDIte]
      rw [dite_eq_right c1, dite_eq_right c1]
      by_cases c2 : 1 + padN n₀ ≤ k.val ∧ k.val < 1 + padN n₀ + m₀
      · simp only [c2, and_self, ↓reduceDIte]
      rw [dite_eq_right c2, dite_eq_right c2]
      by_cases c3 : jIdx n₀ m₀ 0 ≤ k.val ∧ k.val < jIdx n₀ m₀ (logPad n₀)
      · simp only [c3, and_self, ↓reduceDIte]
      rw [dite_eq_right c3, dite_eq_right c3]
      by_cases c4 : k.val = uIdx n₀ m₀
      · simp only [c4, ↓reduceIte]
      rw [ite_eq_right c4, ite_eq_right c4]
      by_cases c5 : k.val = mIdx n₀ m₀
      · simp only [c5, ↓reduceIte]
      rw [ite_eq_right c5, ite_eq_right c5]
      by_cases c6 : tagLen n₀ m₀ + 1 ≤ k.val ∧ k.val < guardIdx n₀ m₀
      · rw [dite_eq_left c6, dite_eq_left c6]
        apply h; by_contra he; push Not at he; obtain ⟨he1, he2⟩ := he
        apply hk; apply Fin.ext; rw [hjd, dIdx]
        have h1 : (k.val - (tagLen n₀ m₀ + 1)) / 2 = i.val := congrArg Fin.val he1
        rw [← he2]
        have : ∀ t : Nat, 2 * (t / 2) + (t % 2 == 1).toNat = t := fun t => by rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega
        have := this (k.val - (tagLen n₀ m₀ + 1)); omega
      · rw [dite_eq_right c6, dite_eq_right c6]
    constructor
    · let D1 (i' : Fin (padN n₀)) (_ : Bool) := decide (i' = i)
      let D0 (i' : Fin (padN n₀)) (b' : Bool) := decide (i' = i ∧ b' = !b)
      exact force_single_sign hRV H j
        (mkTr true (fun _ => false) (fun _ => false) J false false D1 false)
        (mkTr true (fun _ => false) (fun _ => false) J false false D0 false)
        (certifiedBefore_guard φ _) (certifiedBefore_guard φ _)
        ((rawSystem_guard_iff φ _ _ _ _ _ _ _ _).mpr (Or.inr fun i' b' => by
          simp [D1, patternBit, hJv, Fin.ext_iff, eq_comm]))
        (fun h => by
          rcases (rawSystem_guard_iff φ _ _ _ _ _ _ _ _).mp h with hz | he
          · have := hz i (!b); simp [D0] at this
          · have := he i b; simp [D0, patternBit, hJv] at this)
        (hsameD D1 D0 fun i' b' h => by
          rcases h with h | h
          · simp [D1, D0, h]
          · have hb' : b' = !b := by generalize b = bv at h ⊢; cases bv <;> cases b' <;> simp_all
            simp [D1, D0, hb'])
        (by
          have hje : (⟨j.val, j.isLt.trans H.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨dIdx n₀ m₀ i.val b, by rw [← hjd]; exact j.isLt.trans H.isLt⟩ := Fin.ext hjd
          change mkTr true _ _ J _ _ D1 false ⟨j.val, _⟩ = true; rw [hje, mkTr_d]; simp [D1])
        (by
          have hje : (⟨j.val, j.isLt.trans H.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨dIdx n₀ m₀ i.val b, by rw [← hjd]; exact j.isLt.trans H.isLt⟩ := Fin.ext hjd
          change mkTr true _ _ J _ _ D0 false ⟨j.val, _⟩ = false; rw [hje, mkTr_d]; simp [D0])
    · let D0 (_ : Fin (padN n₀)) (_ : Bool) := false
      let D1 (i' : Fin (padN n₀)) (b' : Bool) := decide (i' = i ∧ b' = b)
      exact force_single_neg hRV H j
        (mkTr true (fun _ => false) (fun _ => false) J false false D0 false)
        (mkTr true (fun _ => false) (fun _ => false) J false false D1 false)
        (certifiedBefore_guard φ _) (certifiedBefore_guard φ _)
        ((rawSystem_guard_iff φ _ _ _ _ _ _ _ _).mpr (Or.inl fun _ _ => rfl))
        (fun h => by
          rcases (rawSystem_guard_iff φ _ _ _ _ _ _ _ _).mp h with hz | he
          · have := hz i b; simp [D1] at this
          · have := he i (!b); simp [D1, patternBit, hJv] at this)
        (hsameD D0 D1 fun i' b' h => by rcases h with h | h <;> simp [D0, D1, h])
        (by
          have hje : (⟨j.val, j.isLt.trans H.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨dIdx n₀ m₀ i.val b, by rw [← hjd]; exact j.isLt.trans H.isLt⟩ := Fin.ext hjd
          change mkTr true _ _ J _ _ D0 false ⟨j.val, _⟩ = false; rw [hje, mkTr_d])
        (by
          have hje : (⟨j.val, j.isLt.trans H.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨dIdx n₀ m₀ i.val b, by rw [← hjd]; exact j.isLt.trans H.isLt⟩ := Fin.ext hjd
          change mkTr true _ _ J _ _ D1 false ⟨j.val, _⟩ = true; rw [hje, mkTr_d]; simp [D1])

/-- Part B: all tag bits and `m` need both `+` and `-` into `t`; `H` needs `+` into `t`. -/
theorem e6_target_signs_forced {n₀ m₀ r₀ : Nat}
    {φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))} {G : Signs (totalQueries n₀ m₀)}
    (hRV : RelativeValid G.graph (rawSystem φ).system) :
    (∀ j : Fin (targetIdx n₀ m₀), j.val < tagLen n₀ m₀ →
      G.positive ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ j = true ∧
      G.negative ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ j = true) ∧
    (G.positive ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨mIdx n₀ m₀, by simp [targetIdx, guardIdx, mIdx]; omega⟩ = true ∧
      G.negative ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨mIdx n₀ m₀, by simp [targetIdx, guardIdx, mIdx]; omega⟩ = true) ∧
    G.positive ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨guardIdx n₀ m₀, by simp [targetIdx]⟩ = true := by
  let t : Fin (totalQueries n₀ m₀) := ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩
  have hrawTarget (x : Transcript (totalQueries n₀ m₀)) (hm : x ⟨mIdx n₀ m₀, by simp [totalQueries, targetIdx, guardIdx, mIdx]; omega⟩ = true)
      (hD : ∀ (i : Fin (padN n₀)) (b : Bool), x ⟨dIdx n₀ m₀ i.val b, by have := i.isLt; simp [totalQueries, targetIdx, guardIdx, dIdx]; cases b <;> simp; omega⟩ = false)
      (hh : x ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩ = true) :
      CertifiedBefore (rawSystem φ).system x t.val ∧
      ((rawSystem φ).system t (history x t) ↔
        parityPrefix (tagLen n₀ m₀) (by simp [totalQueries, targetIdx, guardIdx]; omega) x = true) := by
    let x' := mkTr (n₀ := n₀) (m₀ := m₀) (x ⟨sIdx, by simp [totalQueries, targetIdx, guardIdx, tagLen, sIdx]⟩)
      (fun i : Fin (padN n₀) => x ⟨xIdx i.val, by have := i.isLt; simp [totalQueries, targetIdx, guardIdx, tagLen, xIdx]; omega⟩)
      (fun j : Fin m₀ => x ⟨yIdx n₀ j.val, by have := j.isLt; simp [totalQueries, targetIdx, guardIdx, tagLen, yIdx]; omega⟩)
      (fun r : Fin (logPad n₀) => x ⟨jIdx n₀ m₀ r.val, by have := r.isLt; simp [totalQueries, targetIdx, guardIdx, tagLen, jIdx]; omega⟩)
      (x ⟨uIdx n₀ m₀, by simp [totalQueries, targetIdx, guardIdx, tagLen, uIdx]; omega⟩)
      true (fun _ _ => false) true
    have hheq : history x t = history x' t := funext fun k => by
      have := decompose_transcript x ⟨k.val, k.isLt.trans t.isLt⟩ k.isLt
      simp only [history, hm, hh, hD] at this ⊢; exact this
    have hc : CertifiedBefore (rawSystem φ).system x t.val := by
      intro k hk hxk
      have hke : x k = x' k := by
        have := congrFun hheq ⟨k.val, hk⟩; exact this
      have hhk : history x k = history x' k := funext fun r =>
        congrFun hheq ⟨r.val, r.isLt.trans hk⟩
      have hkt := certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun _ => Or.inl fun _ _ => rfl) k hk (hke ▸ hxk)
      exact (congrArg ((rawSystem φ).system k) hhk.symm).mp hkt
    have hpe : parityPrefix (tagLen n₀ m₀) (by simp [totalQueries, targetIdx, guardIdx]; omega) x =
        parityPrefix (tagLen n₀ m₀) (by simp [totalQueries, targetIdx, guardIdx]; omega) x' :=
      parityPrefix_congr _ fun r hr => congrFun hheq ⟨r, by simp [t, targetIdx, guardIdx]; omega⟩
    have hrt := rawSystem_target_iff φ
      (x ⟨sIdx, by simp [totalQueries, targetIdx, guardIdx, tagLen, sIdx]⟩)
      (fun i : Fin (padN n₀) => x ⟨xIdx i.val, by have := i.isLt; simp [totalQueries, targetIdx, guardIdx, tagLen, xIdx]; omega⟩)
      (fun j : Fin m₀ => x ⟨yIdx n₀ j.val, by have := j.isLt; simp [totalQueries, targetIdx, guardIdx, tagLen, yIdx]; omega⟩)
      (fun r : Fin (logPad n₀) => x ⟨jIdx n₀ m₀ r.val, by have := r.isLt; simp [totalQueries, targetIdx, guardIdx, tagLen, jIdx]; omega⟩)
      (x ⟨uIdx n₀ m₀, by simp [totalQueries, targetIdx, guardIdx, tagLen, uIdx]; omega⟩)
      true (fun _ _ => false) true
    exact ⟨hc, by
      have hheq' : history x ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ =
          history x' ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ := hheq
      rw [show t = ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ from rfl, hheq', hpe]
      exact hrt.trans (by simp [x'])⟩
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · let mk (bitA bitB : Bool) (other : Nat) : Transcript (totalQueries n₀ m₀) := fun q =>
      if q.val = j.val then bitA
      else if q.val = other then bitB
      else if q.val = mIdx n₀ m₀ ∨ q.val = guardIdx n₀ m₀ then true
      else false
    have htg := tagLen_ge n₀ m₀
    let other := if j.val = 0 then 1 else 0
    have hot : other < tagLen n₀ m₀ ∧ other ≠ j.val := by dsimp [other]; split_ifs <;> omega
    have hinfo (a b : Bool) := hrawTarget (mk a b other)
      (by simp only [mk, mIdx, show tagLen n₀ m₀ ≠ j.val by omega, show tagLen n₀ m₀ ≠ other by omega, ↓reduceIte, true_or])
      (fun i bd => by
        simp only [mk, dIdx, mIdx, guardIdx]
        have := i.isLt; have : bd.toNat < 2 := by cases bd <;> decide
        simp only [show ¬ tagLen n₀ m₀ + 1 + 2 * i.val + bd.toNat = j.val by omega,
          show ¬ tagLen n₀ m₀ + 1 + 2 * i.val + bd.toNat = other by omega,
          show ¬ (tagLen n₀ m₀ + 1 + 2 * i.val + bd.toNat = tagLen n₀ m₀ ∨
            tagLen n₀ m₀ + 1 + 2 * i.val + bd.toNat = tagLen n₀ m₀ + 1 + 2 * padN n₀) by omega, ↓reduceIte])
      (by simp only [mk, guardIdx, mIdx, show tagLen n₀ m₀ + 1 + 2 * padN n₀ ≠ j.val by omega,
        show tagLen n₀ m₀ + 1 + 2 * padN n₀ ≠ other by omega, ↓reduceIte, or_true])
    have hp00 : parityPrefix (tagLen n₀ m₀) (by simp [totalQueries, targetIdx, guardIdx]; omega) (mk false false other) = false := by
      have hz : ∀ k (hk : k ≤ tagLen n₀ m₀),
          parityPrefix k (by simp [totalQueries, targetIdx, guardIdx]; omega) (mk false false other) = false := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk; rw [parityPrefix_succ, ih (by omega)]
          have : mk false false other ⟨k, by simp [totalQueries, targetIdx, guardIdx]; omega⟩ = false := by
            simp only [mk, mIdx, guardIdx]
            by_cases h1 : k = j.val
            · simp [h1]
            by_cases h2 : k = other
            · simp [h2]
            simp only [h1, h2, show ¬ (k = tagLen n₀ m₀ ∨ k = tagLen n₀ m₀ + 1 + 2 * padN n₀) by omega, ↓reduceIte]
          simp [this]
      exact hz _ le_rfl
    have hp10 := parityPrefix_flip (by simp [totalQueries, targetIdx, guardIdx]; omega)
      (u := mk true false other) (v := mk false false other) j.val hj
      (by simp [mk]) (fun s hs hne => by simp [mk, hne])
    rw [hp00] at hp10
    have hp01 := parityPrefix_flip (by simp [totalQueries, targetIdx, guardIdx]; omega)
      (u := mk false true other) (v := mk false false other) other hot.1
      (by simp [mk, hot.2]) (fun s hs hne => by simp [mk, hne])
    rw [hp00] at hp01
    have hp11 := parityPrefix_flip (by simp [totalQueries, targetIdx, guardIdx]; omega)
      (u := mk true true other) (v := mk false true other) j.val hj
      (by simp [mk]) (fun s hs hne => by simp [mk, hne])
    rw [hp01] at hp11
    constructor
    · exact force_single_sign hRV t j (mk true false other) (mk false false other)
        (hinfo true false).1 (hinfo false false).1
        ((hinfo true false).2.mpr hp10) (by rw [(hinfo false false).2, hp00]; decide)
        (fun k hk => by simp [history, mk, show k.val ≠ j.val from fun e => hk (Fin.ext e)])
        (by simp [history, mk]) (by simp [history, mk])
    · exact force_single_neg hRV t j (mk false true other) (mk true true other)
        (hinfo false true).1 (hinfo true true).1
        ((hinfo false true).2.mpr hp01) (by rw [(hinfo true true).2, hp11]; decide)
        (fun k hk => by simp [history, mk, show k.val ≠ j.val from fun e => hk (Fin.ext e)])
        (by simp [history, mk]) (by simp [history, mk])
  · -- `m`: toggle `u` to control parity while fixing `s = true, X' = 0, Y = 0, J = 0`.
    let xU (u m : Bool) (D : Fin (padN n₀) → Bool → Bool) :=
      mkTr (n₀ := n₀) (m₀ := m₀) true (fun _ => false) (fun _ => false) (fun _ => false) u m D true
    have hflip := parityPrefix_flip (k := tagLen n₀ m₀) (by simp [totalQueries, targetIdx, guardIdx]; omega)
      (u := xU true true (patternBit true (fun _ => false) (fun _ => false)))
      (v := xU false true (patternBit true (fun _ => false) (fun _ => false)))
      (uIdx n₀ m₀) (by simp [uIdx, tagLen])
      (by simp [xU, mkTr_u])
      (fun s hs hne => by simp only [xU, mkTr, hne, ↓reduceIte])
    obtain ⟨u1, hu1⟩ : ∃ u1 : Bool,
        parityPrefix (tagLen n₀ m₀) (by simp [totalQueries, targetIdx, guardIdx]; omega)
          (xU u1 true (patternBit true (fun _ => false) (fun _ => false))) = true := by
      cases hp : parityPrefix (tagLen n₀ m₀) _ (xU false true (patternBit true (fun _ => false) (fun _ => false)))
      · exact ⟨true, by rw [hflip, hp]; rfl⟩
      · exact ⟨false, hp⟩
    obtain ⟨u0, hu0⟩ : ∃ u0 : Bool,
        parityPrefix (tagLen n₀ m₀) (by simp [totalQueries, targetIdx, guardIdx]; omega)
          (xU u0 true (fun _ _ => false)) = false := by
      have hf0 := parityPrefix_flip (k := tagLen n₀ m₀) (by simp [totalQueries, targetIdx, guardIdx]; omega)
        (u := xU true true (fun _ _ => false)) (v := xU false true (fun _ _ => false))
        (uIdx n₀ m₀) (by simp [uIdx, tagLen]) (by simp [xU, mkTr_u])
        (fun s hs hne => by simp only [xU, mkTr, hne, ↓reduceIte])
      cases hp : parityPrefix (tagLen n₀ m₀) _ (xU false true (fun _ _ => false))
      · exact ⟨false, hp⟩
      · exact ⟨true, by rw [hf0, hp]; rfl⟩
    let mj : Fin t.val := ⟨mIdx n₀ m₀, by simp [t, targetIdx, guardIdx, mIdx]; omega⟩
    have hDnz : ¬ ∀ i b, patternBit (n₀ := n₀) true (fun _ => false) (fun _ => false) i b = false := by
      obtain ⟨i, b, hb⟩ := pattern_nonzero (n₀ := n₀) true (fun _ => false) (fun _ => false)
      intro h; rw [h i b] at hb; cases hb
    constructor
    · exact force_single_sign hRV t mj
        (xU u1 true (patternBit true (fun _ => false) (fun _ => false)))
        (xU u1 false (patternBit true (fun _ => false) (fun _ => false)))
        (certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun _ => Or.inr fun _ _ => rfl))
        (certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun _ => Or.inr fun _ _ => rfl))
        ((rawSystem_target_iff φ _ _ _ _ _ _ _ _).mpr ⟨rfl, Or.inr ⟨rfl, hu1⟩⟩)
        (fun h => by
          rcases ((rawSystem_target_iff φ _ _ _ _ _ _ _ _).mp h).2 with ⟨_, hz | ⟨hs, _⟩⟩ | ⟨hm, _⟩
          · exact hDnz hz
          · cases hs
          · cases hm)
        (fun k hk => by simp only [history, xU, mkTr, show k.val ≠ mIdx n₀ m₀ from fun e => hk (Fin.ext e), ↓reduceIte])
        (by simp [history, mj, xU, mkTr_m]) (by simp [history, mj, xU, mkTr_m])
    · exact force_single_neg hRV t mj
        (xU u0 false (fun _ _ => false)) (xU u0 true (fun _ _ => false))
        (certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun _ => Or.inl fun _ _ => rfl))
        (certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun _ => Or.inl fun _ _ => rfl))
        ((rawSystem_target_iff φ _ _ _ _ _ _ _ _).mpr ⟨rfl, Or.inl ⟨rfl, Or.inl fun _ _ => rfl⟩⟩)
        (fun h => by
          rcases ((rawSystem_target_iff φ _ _ _ _ _ _ _ _).mp h).2 with ⟨hm, _⟩ | ⟨_, hp⟩
          · cases hm
          · rw [hu0] at hp; cases hp)
        (fun k hk => by simp only [history, xU, mkTr, show k.val ≠ mIdx n₀ m₀ from fun e => hk (Fin.ext e), ↓reduceIte])
        (by simp [history, mj, xU, mkTr_m]) (by simp [history, mj, xU, mkTr_m])
  · -- `+H`
    let hj : Fin t.val := ⟨guardIdx n₀ m₀, by simp [t, targetIdx]⟩
    exact force_single_sign hRV t hj
      (mkTr false (fun _ => false) (fun _ => false) (fun _ => false) false false (fun _ _ => false) true)
      (mkTr false (fun _ => false) (fun _ => false) (fun _ => false) false false (fun _ _ => false) false)
      (certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun _ => Or.inl fun _ _ => rfl))
      (certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun h => by cases h))
      ((rawSystem_target_iff φ _ _ _ _ _ _ _ _).mpr ⟨rfl, Or.inl ⟨rfl, Or.inl fun _ _ => rfl⟩⟩)
      (fun h => by have := ((rawSystem_target_iff φ _ _ _ _ _ _ _ _).mp h).1; cases this)
      (fun k hk => by simp only [history, mkTr, show k.val ≠ guardIdx n₀ m₀ from fun e => hk (Fin.ext e), ↓reduceIte])
      (by simp [history, hj, mkTr_h]) (by simp [history, hj, mkTr_h])

/-- Part C1: forcing group `s = true, J = i` forces at least one of `−D_{i, 0}` or `−D_{i, 1}`. -/
theorem e6_forced_pairs {n₀ m₀ r₀ : Nat}
    {φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))} {G : Signs (totalQueries n₀ m₀)}
    (hRV : RelativeValid G.graph (rawSystem φ).system) (i : Fin (padN n₀)) :
    G.negative ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨dIdx n₀ m₀ i.val false, by simp [targetIdx, guardIdx, dIdx]⟩ = true ∨
    G.negative ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨dIdx n₀ m₀ i.val true, by simp [targetIdx, guardIdx, dIdx]⟩ = true := by
  let t : Fin (totalQueries n₀ m₀) := ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩
  let J := binaryTranscript (logPad n₀) i.val
  have hJv : binaryValue J = i.val := by
    simp [J, binaryValue_encode, Nat.mod_eq_of_lt (show i.val < 2 ^ logPad n₀ from i.isLt)]
  by_contra h; push Not at h
  have hf0 : G.negative t ⟨dIdx n₀ m₀ i.val false, by simp [t, targetIdx, guardIdx, dIdx]⟩ = false := Bool.eq_false_iff.mpr h.1
  have hf1 : G.negative t ⟨dIdx n₀ m₀ i.val true, by simp [t, targetIdx, guardIdx, dIdx]⟩ = false := Bool.eq_false_iff.mpr h.2
  let x := mkTr (n₀ := n₀) (m₀ := m₀) true (fun _ => false) (fun _ => false) J false false (fun _ _ => false) true
  let y := mkTr (n₀ := n₀) (m₀ := m₀) true (fun _ => false) (fun _ => false) J false false (patternBit true (fun _ => false) J) true
  have hle : LocalLE G.graph t (history x t) (history y t) := by
    intro k
    by_cases hd : tagLen n₀ m₀ + 1 ≤ k.val ∧ k.val < guardIdx n₀ m₀
    · let off := k.val - (tagLen n₀ m₀ + 1)
      let i' : Fin (padN n₀) := ⟨off / 2, by simp [off, guardIdx] at hd ⊢; omega⟩
      let b' : Bool := (off % 2 == 1)
      have hkd : k.val = dIdx n₀ m₀ i'.val b' := by
        simp only [dIdx, i', b', off]
        have : ∀ t : Nat, 2 * (t / 2) + (t % 2 == 1).toNat = t := fun t => by rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega
        have := this (k.val - (tagLen n₀ m₀ + 1)); omega
      have hxk : history x t k = false := by
        dsimp only [history, x]
        rw [show (⟨k.val, k.isLt.trans t.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨dIdx n₀ m₀ i'.val b', by rw [← hkd]; exact k.isLt.trans t.isLt⟩ from Fin.ext hkd, mkTr_d]
      have hyk : history y t k = decide (i'.val = i.val) := by
        dsimp only [history, y]
        rw [show (⟨k.val, k.isLt.trans t.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨dIdx n₀ m₀ i'.val b', by rw [← hkd]; exact k.isLt.trans t.isLt⟩ from Fin.ext hkd, mkTr_d]
        simp [patternBit, hJv, eq_comm]
      refine ⟨fun _ hp => Bool.noConfusion (hxk.symm.trans hp), fun hn hq => ?_⟩
      rw [hyk, decide_eq_true_eq] at hq
      cases hb' : b'
      · have hke : k = ⟨dIdx n₀ m₀ i.val false, by simp [t, targetIdx, guardIdx, dIdx]⟩ := Fin.ext (by rw [hkd, hq, hb'])
        rw [hke] at hn; simp [Signs.graph, hf0] at hn
      · have hke : k = ⟨dIdx n₀ m₀ i.val true, by simp [t, targetIdx, guardIdx, dIdx]⟩ := Fin.ext (by rw [hkd, hq, hb'])
        rw [hke] at hn; simp [Signs.graph, hf1] at hn
    · have hxy : history x t k = history y t k := by simp only [history, x, y, mkTr, hd, ↓reduceDIte]
      exact ⟨fun _ hp => hxy ▸ hp, fun _ hq => hxy.symm ▸ hq⟩
  have hres := hRV t x y
    (certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun _ => Or.inl fun _ _ => rfl))
    (certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun _ => Or.inr fun _ _ => rfl))
    hle ((rawSystem_target_iff φ _ _ _ _ _ _ _ _).mpr ⟨rfl, Or.inl ⟨rfl, Or.inl fun _ _ => rfl⟩⟩)
  rcases ((rawSystem_target_iff φ _ _ _ _ _ _ _ _).mp hres).2 with ⟨_, hz | ⟨hs, _⟩⟩ | ⟨hm, _⟩
  · have := hz i false; simp [patternBit, hJv] at this
  · cases hs
  · cases hm

private theorem sum_range_interval (N a b : Nat) (hab : a ≤ b) (hb : b ≤ N) :
    (∑ j : Fin N, if a ≤ j.val ∧ j.val < b then (1 : Nat) else 0) = b - a := by
  have hlt : ∀ M c, c ≤ M → (∑ j : Fin M, if j.val < c then (1 : Nat) else 0) = c := by
    intro M; induction M with
    | zero => intro c hc; simp; omega
    | succ M ih =>
      intro c hc
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      by_cases h : c ≤ M
      · rw [ih c h, ite_eq_right (by omega), Nat.add_zero]
      · have hc' : c = M + 1 := by omega
        subst hc'
        rw [show (∑ j : Fin M, if j.val < M + 1 then (1 : Nat) else 0) = ∑ j : Fin M, if j.val < M then 1 else 0 from
          Finset.sum_congr rfl fun j _ => by simp [j.isLt, show j.val < M + 1 by omega], ih M le_rfl, ite_eq_left (Nat.lt_succ_self M)]
  have hadd : (∑ j : Fin N, if j.val < a then (1 : Nat) else 0) +
      (∑ j : Fin N, if a ≤ j.val ∧ j.val < b then (1 : Nat) else 0) =
      ∑ j : Fin N, if j.val < b then (1 : Nat) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by by_cases h1 : j.val < a <;> by_cases h2 : j.val < b <;> simp [h1, h2]; omega
  rw [hlt N a (hab.trans hb), hlt N b hb] at hadd; omega

theorem e6_witnessSigns_card (n₀ m₀ : Nat) (X : Transcript (padN n₀)) :
    signCount (witnessSigns n₀ m₀ X) = budget n₀ m₀ := by
  unfold signCount
  change ∑ i : Fin (guardIdx n₀ m₀ + 1 + 1), ∑ j : Fin i.val,
      ((if (witnessSigns n₀ m₀ X).positive i j then 1 else 0) +
       (if (witnessSigns n₀ m₀ X).negative i j then 1 else 0)) = budget n₀ m₀
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hpref : (∑ i : Fin (guardIdx n₀ m₀), ∑ j : Fin i.castSucc.castSucc.val,
      ((if (witnessSigns n₀ m₀ X).positive i.castSucc.castSucc j then 1 else 0) +
       (if (witnessSigns n₀ m₀ X).negative i.castSucc.castSucc j then 1 else 0))) = 0 := by
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    simp [witnessSigns, targetIdx, show i.val ≠ guardIdx n₀ m₀ by omega, show i.val ≠ guardIdx n₀ m₀ + 1 by omega]
  have hH : (∑ j : Fin (guardIdx n₀ m₀),
      ((if isGuardDep n₀ m₀ j.val then 1 else 0) + (if isGuardDep n₀ m₀ j.val then 1 else 0))) =
      guardBudget n₀ := by
    have hsplit : (∑ j : Fin (guardIdx n₀ m₀), if isGuardDep n₀ m₀ j.val then (1 : Nat) else 0) =
        (∑ j : Fin (guardIdx n₀ m₀), if 0 ≤ j.val ∧ j.val < 1 then 1 else 0) +
        (∑ j : Fin (guardIdx n₀ m₀), if 1 ≤ j.val ∧ j.val < 1 + padN n₀ then 1 else 0) +
        (∑ j : Fin (guardIdx n₀ m₀), if jIdx n₀ m₀ 0 ≤ j.val ∧ j.val < jIdx n₀ m₀ (logPad n₀) then 1 else 0) +
        (∑ j : Fin (guardIdx n₀ m₀), if tagLen n₀ m₀ + 1 ≤ j.val ∧ j.val < guardIdx n₀ m₀ then 1 else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpn := padN_ge_two n₀
      simp only [isGuardDep, sIdx, jIdx, tagLen, guardIdx]
      by_cases h1 : j.val = 0
      · simp [h1]
      by_cases h2 : 1 ≤ j.val ∧ j.val < 1 + padN n₀
      · simp [h1, h2.1, h2.2, show ¬ (1 + padN n₀ + m₀ + logPad n₀ + 1 + 1 ≤ j.val) by omega, show ¬ j.val < 1 by omega]; omega
      by_cases h3 : 1 + padN n₀ + m₀ + 0 ≤ j.val ∧ j.val < 1 + padN n₀ + m₀ + logPad n₀
      · simp [h1, h2, h3.2, show ¬ j.val < 1 by omega, show ¬ (1 + padN n₀ + m₀ + logPad n₀ + 1 + 1 ≤ j.val) by omega]
      by_cases h4 : 1 + padN n₀ + m₀ + logPad n₀ + 1 + 1 ≤ j.val ∧ j.val < 1 + padN n₀ + m₀ + logPad n₀ + 1 + 1 + 2 * padN n₀
      · simp [h1, h2, h4.1, h4.2, show ¬ j.val < 1 by omega]; omega
      have h3' : ¬ (1 + padN n₀ + m₀ ≤ j.val ∧ j.val < 1 + padN n₀ + m₀ + logPad n₀) := by omega
      simp [h1, h2, h3', show ¬ j.val < 1 by omega]
    rw [Finset.sum_add_distrib, hsplit,
      sum_range_interval _ 0 1 (by omega) (by simp [guardIdx, tagLen]; omega),
      sum_range_interval _ 1 (1 + padN n₀) (by omega) (by simp [guardIdx, tagLen]; omega),
      sum_range_interval _ (jIdx n₀ m₀ 0) (jIdx n₀ m₀ (logPad n₀)) (by simp [jIdx]) (by simp [guardIdx, tagLen, jIdx]; omega),
      sum_range_interval _ (tagLen n₀ m₀ + 1) (guardIdx n₀ m₀) (by simp [guardIdx]) le_rfl]
    simp only [guardBudget, guardIdx, tagLen, jIdx]; omega
  have hTpos : (∑ j : Fin (targetIdx n₀ m₀),
      if decide (j.val < tagLen n₀ m₀ ∨ j.val = mIdx n₀ m₀ ∨ j.val = guardIdx n₀ m₀) then (1 : Nat) else 0) =
      tagLen n₀ m₀ + 2 := by
    have hs : (∑ j : Fin (targetIdx n₀ m₀),
        if decide (j.val < tagLen n₀ m₀ ∨ j.val = mIdx n₀ m₀ ∨ j.val = guardIdx n₀ m₀) then (1 : Nat) else 0) =
        (∑ j : Fin (targetIdx n₀ m₀), if 0 ≤ j.val ∧ j.val < tagLen n₀ m₀ + 1 then 1 else 0) +
        (∑ j : Fin (targetIdx n₀ m₀), if guardIdx n₀ m₀ ≤ j.val ∧ j.val < guardIdx n₀ m₀ + 1 then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      have hpn := padN_ge_two n₀
      simp only [mIdx, guardIdx]
      by_cases h1 : j.val < tagLen n₀ m₀
      · simp [h1, show j.val < tagLen n₀ m₀ + 1 by omega, show ¬ tagLen n₀ m₀ + 1 + 2 * padN n₀ ≤ j.val by omega]
      by_cases h2 : j.val = tagLen n₀ m₀
      · simp [h2, show ¬ tagLen n₀ m₀ + 1 + 2 * padN n₀ ≤ tagLen n₀ m₀ by omega]
      by_cases h3 : j.val = tagLen n₀ m₀ + 1 + 2 * padN n₀
      · simp [h3, show ¬ tagLen n₀ m₀ + 1 + 2 * padN n₀ < tagLen n₀ m₀ + 1 by omega]
      simp [h1, h2, h3, show ¬ j.val < tagLen n₀ m₀ + 1 by omega]; omega
    rw [hs, sum_range_interval (targetIdx n₀ m₀) 0 (tagLen n₀ m₀ + 1) (by omega) (by simp [targetIdx, guardIdx]; omega),
      sum_range_interval (targetIdx n₀ m₀) (guardIdx n₀ m₀) (guardIdx n₀ m₀ + 1) (by omega) (by simp [targetIdx])]; omega
  have hTdata : (∑ j : Fin (targetIdx n₀ m₀),
      if hj : tagLen n₀ m₀ + 1 ≤ j.val ∧ j.val < guardIdx n₀ m₀ then
        if decide ((j.val - (tagLen n₀ m₀ + 1)) % 2 =
            (X ⟨(j.val - (tagLen n₀ m₀ + 1)) / 2, by simp [guardIdx] at hj; omega⟩).toNat) then (1 : Nat) else 0
      else 0) = padN n₀ := by
    let emb : Fin (padN n₀) ↪ Fin (targetIdx n₀ m₀) :=
      ⟨fun i => ⟨dIdx n₀ m₀ i.val (X i), by simp [targetIdx, guardIdx, dIdx]; have := i.isLt; cases X i <;> simp⟩,
       fun a b e => by
        have := congrArg Fin.val e; simp only [dIdx] at this
        have ha : (X a).toNat < 2 := by cases X a <;> decide
        have hb : (X b).toNat < 2 := by cases X b <;> decide
        exact Fin.ext (by omega)⟩
    have hsum := Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)
      (f := fun j : Fin (targetIdx n₀ m₀) =>
        if hj : tagLen n₀ m₀ + 1 ≤ j.val ∧ j.val < guardIdx n₀ m₀ then
          if decide ((j.val - (tagLen n₀ m₀ + 1)) % 2 =
              (X ⟨(j.val - (tagLen n₀ m₀ + 1)) / 2, by simp [guardIdx] at hj; omega⟩).toNat) then (1 : Nat) else 0
        else 0)
      (fun j _ hnot => by
        split_ifs with hj hm
        · exfalso; apply hnot; rw [Finset.mem_map]
          refine ⟨⟨(j.val - (tagLen n₀ m₀ + 1)) / 2, by simp [guardIdx] at hj; omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
          simp only [emb, Function.Embedding.coeFn_mk, dIdx]
          simp only [decide_eq_true_eq] at hm
          rw [← hm]; omega
        · rfl
        · rfl)
    rw [← hsum, Finset.sum_map]
    have h1 : ∀ i : Fin (padN n₀),
        (if hj : tagLen n₀ m₀ + 1 ≤ (emb i).val ∧ (emb i).val < guardIdx n₀ m₀ then
          if decide (((emb i).val - (tagLen n₀ m₀ + 1)) % 2 =
              (X ⟨((emb i).val - (tagLen n₀ m₀ + 1)) / 2, by simp [guardIdx] at hj; omega⟩).toNat) then (1 : Nat) else 0
        else 0) = 1 := by
      intro i
      have hbt : (X i).toNat < 2 := by cases X i <;> decide
      have hj : tagLen n₀ m₀ + 1 ≤ (emb i).val ∧ (emb i).val < guardIdx n₀ m₀ := by
        simp [emb, dIdx, guardIdx]; have := i.isLt; omega
      have hsub : (emb i).val - (tagLen n₀ m₀ + 1) = 2 * i.val + (X i).toNat := by simp [emb, dIdx]; omega
      simp only [hj, and_self, ↓reduceDIte, hsub, show (2 * i.val + (X i).toNat) / 2 = i.val by omega,
        show (2 * i.val + (X i).toNat) % 2 = (X i).toNat by omega, decide_true, ↓reduceIte]
    exact (Finset.sum_congr rfl fun i _ => h1 i).trans (by simp)
  have hTneg : (∑ j : Fin (targetIdx n₀ m₀),
      if (witnessSigns n₀ m₀ X).negative (Fin.last _) j then (1 : Nat) else 0) =
      tagLen n₀ m₀ + 1 + padN n₀ := by
    have hT1 : (∑ j : Fin (targetIdx n₀ m₀), if 0 ≤ j.val ∧ j.val < tagLen n₀ m₀ + 1 then (1 : Nat) else 0) = tagLen n₀ m₀ + 1 := by
      simpa using sum_range_interval (targetIdx n₀ m₀) 0 (tagLen n₀ m₀ + 1) (by omega) (by simp [targetIdx, guardIdx]; omega)
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (by rw [Finset.sum_add_distrib]; exact congrArg₂ (· + ·) hT1 hTdata)
    simp only [witnessSigns, Fin.val_last, show guardIdx n₀ m₀ + 1 ≠ guardIdx n₀ m₀ by omega,
      targetIdx, ↓reduceIte, mIdx]
    split_ifs <;> simp at * <;> omega
  have hHrow : (∑ j : Fin (guardIdx n₀ m₀ + 1 + 1 |> fun _ => (Fin.last (guardIdx n₀ m₀)).castSucc.val),
      ((if (witnessSigns n₀ m₀ X).positive (Fin.last (guardIdx n₀ m₀)).castSucc j then 1 else 0) +
       (if (witnessSigns n₀ m₀ X).negative (Fin.last (guardIdx n₀ m₀)).castSucc j then 1 else 0))) = guardBudget n₀ := by
    simpa [witnessSigns, Fin.val_castSucc, Fin.val_last] using hH
  have hTrow : (∑ j : Fin (Fin.last (guardIdx n₀ m₀ + 1)).val,
      ((if (witnessSigns n₀ m₀ X).positive (Fin.last (guardIdx n₀ m₀ + 1)) j then 1 else 0) +
       (if (witnessSigns n₀ m₀ X).negative (Fin.last (guardIdx n₀ m₀ + 1)) j then 1 else 0))) =
      targetBaseBudget n₀ m₀ + padN n₀ := by
    rw [Finset.sum_add_distrib]
    have hp' : (∑ j : Fin (Fin.last (guardIdx n₀ m₀ + 1)).val,
        if (witnessSigns n₀ m₀ X).positive (Fin.last (guardIdx n₀ m₀ + 1)) j then 1 else 0) = tagLen n₀ m₀ + 2 := by
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hTpos
      simp only [witnessSigns, Fin.val_last, show guardIdx n₀ m₀ + 1 ≠ guardIdx n₀ m₀ by omega, targetIdx, ↓reduceIte]
    have hn' : (∑ j : Fin (Fin.last (guardIdx n₀ m₀ + 1)).val,
        if (witnessSigns n₀ m₀ X).negative (Fin.last (guardIdx n₀ m₀ + 1)) j then 1 else 0) = tagLen n₀ m₀ + 1 + padN n₀ := hTneg
    rw [hp', hn']; simp [targetBaseBudget]; omega
  rw [hpref, Nat.zero_add, hHrow, hTrow]; simp [budget]; omega

theorem e6_budget_lower_and_structure {n₀ m₀ r₀ : Nat}
    {φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))} {G : Signs (totalQueries n₀ m₀)}
    (hRV : RelativeValid G.graph (rawSystem φ).system) :
    let X : Transcript (padN n₀) := fun i =>
      G.negative ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩ ⟨dIdx n₀ m₀ i.val true, by simp [targetIdx, guardIdx, dIdx]⟩
    SubDAG (witnessSigns n₀ m₀ X).graph G.graph ∧
    budget n₀ m₀ ≤ signCount G ∧
    (signCount G ≤ budget n₀ m₀ → G.graph = (witnessSigns n₀ m₀ X).graph) := by
  let t : Fin (totalQueries n₀ m₀) := ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩
  let H : Fin (totalQueries n₀ m₀) := ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩
  let X : Transcript (padN n₀) := fun i => G.negative t ⟨dIdx n₀ m₀ i.val true, by simp [t, targetIdx, guardIdx, dIdx]⟩
  have hsub : SubDAG (witnessSigns n₀ m₀ X).graph G.graph := by
    have ⟨htag, hm, hh⟩ := e6_target_signs_forced hRV
    constructor
    · intro i j hp
      simp only [Signs.graph, witnessSigns] at hp ⊢
      split_ifs at hp with h1 h2
      · have hie : i = H := Fin.ext h1; subst hie; exact (e6_guard_signs_forced hRV j hp).1
      · have hie : i = t := Fin.ext h2; subst hie
        simp only [decide_eq_true_eq] at hp
        rcases hp with h | h | h
        · exact (htag j h).1
        · exact (show j = ⟨mIdx n₀ m₀, _⟩ from Fin.ext h) ▸ hm.1
        · exact (show j = ⟨guardIdx n₀ m₀, _⟩ from Fin.ext h) ▸ hh
    · intro i j hn
      simp only [Signs.graph, witnessSigns] at hn ⊢
      split_ifs at hn with h1 h2 h3 h4
      · have hie : i = H := Fin.ext h1; subst hie; exact (e6_guard_signs_forced hRV j hn).2
      · have hie : i = t := Fin.ext h2; subst hie
        rcases h3 with h | h
        · exact (htag j h).2
        · exact (show j = ⟨mIdx n₀ m₀, _⟩ from Fin.ext h) ▸ hm.2
      · have hie : i = t := Fin.ext h2; subst hie
        simp only [decide_eq_true_eq] at hn
        let idx : Fin (padN n₀) := ⟨(j.val - (tagLen n₀ m₀ + 1)) / 2, by simp [guardIdx] at h4; omega⟩
        have hne : (j.val - (tagLen n₀ m₀ + 1)) % 2 = (X idx).toNat := hn
        cases hx : X idx with
        | true =>
          rw [hx] at hne; simp only [Bool.toNat_true] at hne
          have hje : j = ⟨dIdx n₀ m₀ idx.val true, by simp [t, targetIdx, guardIdx, dIdx]⟩ :=
            Fin.ext (by simp only [dIdx, idx, Bool.toNat_true]; omega)
          rw [hje]; exact hx
        | false =>
          rw [hx] at hne; simp only [Bool.toNat_false] at hne
          have hje : j = ⟨dIdx n₀ m₀ idx.val false, by simp [t, targetIdx, guardIdx, dIdx]⟩ :=
            Fin.ext (by simp only [dIdx, idx, Bool.toNat_false]; omega)
          rw [hje]
          rcases e6_forced_pairs hRV idx with hf | ht
          · exact hf
          · change X idx = true at ht; rw [hx] at ht; cases ht
  have hcard := e6_witnessSigns_card n₀ m₀ X
  have hge : budget n₀ m₀ ≤ signCount G := hcard ▸ signCount_mono hsub
  refine ⟨hsub, hge, fun hle => ?_⟩
  rw [signCount_eq_dagSignCount] at hcard hle
  exact (subDAG_eq_of_dagSignCount_le hsub (hcard.symm ▸ hle)).symm

/-- E6 (combinatorial equivalence): `∃ X ∀ Y ∃ Z φ(X, Y, Z)` iff `rawSystem φ` has
a certificate-preserving graph of at most `budget n₀ m₀` signs. -/
theorem e6_budget_iff_qbf {n₀ m₀ r₀ : Nat}
    (φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))) :
    (∃ X : Transcript n₀, ∀ Y : Transcript m₀, ∃ Z : Transcript r₀,
      φ.eval (Fin.append X (Fin.append Y Z)) = true) ↔
    ∃ G : Signs (rawSystem φ).q, RelativeValid G.graph (rawSystem φ).system ∧
      signCount G ≤ budget n₀ m₀ := by
  let t : Fin (totalQueries n₀ m₀) := ⟨targetIdx n₀ m₀, by simp [totalQueries]⟩
  let H : Fin (totalQueries n₀ m₀) := ⟨guardIdx n₀ m₀, by simp [totalQueries, targetIdx]⟩
  constructor
  · rintro ⟨X, hX⟩
    let X' : Transcript (padN n₀) := fun i => if hi : i.val < n₀ then X ⟨i.val, hi⟩ else false
    refine ⟨witnessSigns n₀ m₀ X', ?_, (e6_witnessSigns_card n₀ m₀ X').le⟩
    intro i x y hx hy hle hfx
    by_cases hlt : i.val < guardIdx n₀ m₀
    · exact ⟨fun _ => false, by
        simp [rawSystem, show i.val ≠ guardIdx n₀ m₀ by omega,
          show i.val ≠ targetIdx n₀ m₀ by simp [targetIdx]; omega, BooleanCircuit.eval_constant]⟩
    · by_cases hiH : i.val = guardIdx n₀ m₀
      · have hie : i = H := Fin.ext hiH; subst hie
        have hagree : ∀ j : Fin (guardIdx n₀ m₀), isGuardDep n₀ m₀ j.val = true → history x H j = history y H j :=
          fun j hj => Bool.eq_iff_iff.mpr
            ⟨(hle j).1 (by simp [Signs.graph, witnessSigns, H, hj]),
             (hle j).2 (by simp [Signs.graph, witnessSigns, H, hj])⟩
        obtain ⟨Z, hZ⟩ := hfx
        have hHv : H.val = guardIdx n₀ m₀ := rfl
        have hprefH (u : Transcript (totalQueries n₀ m₀)) (idx : Nat) (hi : idx < guardIdx n₀ m₀) :
            Fin.append (history u H) Z ⟨idx, by omega⟩ = u ⟨idx, hi.trans H.isLt⟩ := by
          have heq : (⟨idx, by omega⟩ : Fin (H.val + (rawSystem φ).witnessBits)) = Fin.castAdd _ ⟨idx, hi⟩ := Fin.ext rfl
          rw [heq, Fin.append_left]; rfl
        refine ⟨Z, ?_⟩
        simp only [rawSystem, H, ↓reduceDIte, eval_cast_circuit, BooleanCircuit.eval_ofFormula, guardFormula_eval, Fin.cast_mk] at hZ ⊢
        have hs : Fin.append (history x H) Z ⟨sIdx, by simp [hHv, guardIdx, tagLen, sIdx]⟩ =
            Fin.append (history y H) Z ⟨sIdx, by simp [hHv, guardIdx, tagLen, sIdx]⟩ :=
          (hprefH x sIdx (by simp [guardIdx, tagLen, sIdx])).trans ((hagree ⟨sIdx, by simp [guardIdx, tagLen, sIdx]⟩ (by simp [isGuardDep])).trans (hprefH y sIdx (by simp [guardIdx, tagLen, sIdx])).symm)
        have hx' : (fun a : Fin (padN n₀) => Fin.append (history x H) Z ⟨xIdx a.val, by simp [hHv, guardIdx, tagLen, xIdx]; omega⟩) =
            (fun a : Fin (padN n₀) => Fin.append (history y H) Z ⟨xIdx a.val, by simp [hHv, guardIdx, tagLen, xIdx]; omega⟩) :=
          funext fun a =>
            (hprefH x _ (by simp [guardIdx, tagLen, xIdx]; omega)).trans
              ((hagree ⟨xIdx a.val, by simp [guardIdx, tagLen, xIdx]; omega⟩ (by simp [isGuardDep, xIdx])).trans
                (hprefH y _ (by simp [guardIdx, tagLen, xIdx]; omega)).symm)
        have hj' : (fun r : Fin (logPad n₀) => Fin.append (history x H) Z ⟨jIdx n₀ m₀ r.val, by simp [hHv, guardIdx, tagLen, jIdx]; omega⟩) =
            (fun r : Fin (logPad n₀) => Fin.append (history y H) Z ⟨jIdx n₀ m₀ r.val, by simp [hHv, guardIdx, tagLen, jIdx]; omega⟩) :=
          funext fun r =>
            (hprefH x _ (by simp [guardIdx, tagLen, jIdx]; omega)).trans
              ((hagree ⟨jIdx n₀ m₀ r.val, by simp [guardIdx, tagLen, jIdx]; omega⟩ (by simp [isGuardDep, jIdx]; try omega)).trans
                (hprefH y _ (by simp [guardIdx, tagLen, jIdx]; omega)).symm)
        have hd_lt (a : Fin (padN n₀)) (b : Bool) : dIdx n₀ m₀ a.val b < guardIdx n₀ m₀ := by
          have := a.isLt; simp [guardIdx, dIdx]; cases b <;> simp; omega
        have hd' (a : Fin (padN n₀)) (b : Bool) :
            Fin.append (history x H) Z ⟨dIdx n₀ m₀ a.val b, (hd_lt a b).trans_le (Nat.le_add_right _ _)⟩ =
            Fin.append (history y H) Z ⟨dIdx n₀ m₀ a.val b, (hd_lt a b).trans_le (Nat.le_add_right _ _)⟩ :=
          (hprefH x _ (hd_lt a b)).trans
            ((hagree ⟨dIdx n₀ m₀ a.val b, hd_lt a b⟩ (by
              have := hd_lt a b; simp [isGuardDep, dIdx, guardIdx] at this ⊢; try omega)).trans
              (hprefH y _ (hd_lt a b)).symm)
        rcases hZ with hZ | hZ
        · exact Or.inl fun i b => (hd' i b).symm.trans (hZ i b)
        · exact Or.inr fun i b =>
            (hd' i b).symm.trans ((hZ i b).trans
              (congrFun (congrFun (congr (congr (congrArg patternBit hs) hx') hj') i) b))
      · have hit : i = t := Fin.ext (by have := i.isLt; have : i.val < totalQueries n₀ m₀ := this; simp [t, totalQueries, targetIdx] at this ⊢; omega)
        subst hit
        have htag : ∀ j : Fin (targetIdx n₀ m₀), j.val < tagLen n₀ m₀ → history x t j = history y t j :=
          fun j hj => Bool.eq_iff_iff.mpr
            ⟨(hle j).1 (by simp [Signs.graph, witnessSigns, t, show targetIdx n₀ m₀ ≠ guardIdx n₀ m₀ by simp [targetIdx], hj]),
             (hle j).2 (by simp [Signs.graph, witnessSigns, t, show targetIdx n₀ m₀ ≠ guardIdx n₀ m₀ by simp [targetIdx], hj])⟩
        have hm : x ⟨mIdx n₀ m₀, by simp [rawSystem, totalQueries, targetIdx, guardIdx, mIdx]; omega⟩ =
            y ⟨mIdx n₀ m₀, by simp [rawSystem, totalQueries, targetIdx, guardIdx, mIdx]; omega⟩ :=
          Bool.eq_iff_iff.mpr
            ⟨(hle ⟨mIdx n₀ m₀, by simp [t, targetIdx, guardIdx, mIdx]; omega⟩).1
              (by simp [Signs.graph, witnessSigns, t, show targetIdx n₀ m₀ ≠ guardIdx n₀ m₀ by simp [targetIdx]]),
             (hle ⟨mIdx n₀ m₀, by simp [t, targetIdx, guardIdx, mIdx]; omega⟩).2
              (by simp [Signs.graph, witnessSigns, t, show targetIdx n₀ m₀ ≠ guardIdx n₀ m₀ by simp [targetIdx]])⟩
        let s := x ⟨sIdx, by simp [rawSystem, totalQueries, targetIdx, guardIdx, tagLen, sIdx]⟩
        let Xp : Transcript (padN n₀) := fun a => x ⟨xIdx a.val, by simp [rawSystem, totalQueries, targetIdx, guardIdx, tagLen, xIdx]; omega⟩
        let Y : Transcript m₀ := fun j => x ⟨yIdx n₀ j.val, by simp [rawSystem, totalQueries, targetIdx, guardIdx, tagLen, yIdx]; omega⟩
        let J : Transcript (logPad n₀) := fun r => x ⟨jIdx n₀ m₀ r.val, by simp [rawSystem, totalQueries, targetIdx, guardIdx, tagLen, jIdx]; omega⟩
        let u := x ⟨uIdx n₀ m₀, by simp [rawSystem, totalQueries, targetIdx, guardIdx, tagLen, uIdx]; omega⟩
        let mv := x ⟨mIdx n₀ m₀, by simp [rawSystem, totalQueries, targetIdx, guardIdx, mIdx]; omega⟩
        let Dx (a : Fin (padN n₀)) (b : Bool) := x ⟨dIdx n₀ m₀ a.val b, by have := a.isLt; simp [rawSystem, totalQueries, targetIdx, guardIdx, dIdx]; cases b <;> simp; omega⟩
        let Dy (a : Fin (padN n₀)) (b : Bool) := y ⟨dIdx n₀ m₀ a.val b, by have := a.isLt; simp [rawSystem, totalQueries, targetIdx, guardIdx, dIdx]; cases b <;> simp; omega⟩
        have hheqX : history x t = history (mkTr s Xp Y J u mv Dx (x H)) t :=
          funext fun k => decompose_transcript x ⟨k.val, k.isLt.trans t.isLt⟩ k.isLt
        rw [hheqX] at hfx
        change (rawSystem φ).system ⟨targetIdx n₀ m₀, by simp [rawSystem, totalQueries]⟩ _ at hfx
        rw [rawSystem_target_iff] at hfx
        have hhx : x H = true := hfx.1
        have hhy : y H = true := (hle ⟨guardIdx n₀ m₀, by simp [t, targetIdx]⟩).1
          (by simp [Signs.graph, witnessSigns, t, show targetIdx n₀ m₀ ≠ guardIdx n₀ m₀ by simp [targetIdx]]) hhx
        have hheqY : history y t = history (mkTr s Xp Y J u mv Dy true) t := by
          funext k
          have hd := decompose_transcript y ⟨k.val, k.isLt.trans t.isLt⟩ k.isLt
          have htag_eq (idx : Nat) (hi : idx < tagLen n₀ m₀) :
              y ⟨idx, by simp [rawSystem, totalQueries, targetIdx, guardIdx]; omega⟩ =
              x ⟨idx, by simp [rawSystem, totalQueries, targetIdx, guardIdx]; omega⟩ :=
            (htag ⟨idx, by simp [targetIdx, guardIdx]; omega⟩ hi).symm
          have h1 : y ⟨sIdx, by simp [rawSystem, totalQueries, targetIdx, guardIdx, tagLen, sIdx]⟩ = s := htag_eq sIdx (by simp [sIdx, tagLen])
          have h2 : (fun a : Fin (padN n₀) => y ⟨xIdx a.val, by simp [rawSystem, totalQueries, targetIdx, guardIdx, tagLen, xIdx]; omega⟩) = Xp :=
            funext fun a => htag_eq (xIdx a.val) (by simp [xIdx, tagLen]; omega)
          have h3 : (fun j : Fin m₀ => y ⟨yIdx n₀ j.val, by simp [rawSystem, totalQueries, targetIdx, guardIdx, tagLen, yIdx]; omega⟩) = Y :=
            funext fun j => htag_eq (yIdx n₀ j.val) (by simp [yIdx, tagLen]; omega)
          have h4 : (fun r : Fin (logPad n₀) => y ⟨jIdx n₀ m₀ r.val, by simp [rawSystem, totalQueries, targetIdx, guardIdx, tagLen, jIdx]; omega⟩) = J :=
            funext fun r => htag_eq (jIdx n₀ m₀ r.val) (by simp [jIdx, tagLen])
          have h5 : y ⟨uIdx n₀ m₀, by simp [rawSystem, totalQueries, targetIdx, guardIdx, tagLen, uIdx]; omega⟩ = u :=
            htag_eq (uIdx n₀ m₀) (by simp [uIdx, tagLen])
          have h6 : y ⟨mIdx n₀ m₀, by simp [rawSystem, totalQueries, targetIdx, guardIdx, mIdx]; omega⟩ = mv := hm.symm
          change y ⟨k.val, k.isLt.trans t.isLt⟩ = mkTr s Xp Y J u mv Dy true ⟨k.val, k.isLt.trans t.isLt⟩
          rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← hhy]; exact hd
        rw [hheqY]
        change (rawSystem φ).system ⟨targetIdx n₀ m₀, by simp [rawSystem, totalQueries]⟩ _
        rw [rawSystem_target_iff]
        refine ⟨rfl, ?_⟩
        rcases hfx.2 with ⟨hmf, hdx⟩ | ⟨hmt, hpar⟩
        · refine Or.inl ⟨hmf, ?_⟩
          rcases hdx with hdx0 | ⟨hsf, hZ⟩
          · -- `y` satisfies guard `H = true`, so either `Dy = 0` or `Dy = C(T)`.
            have hyH : (rawSystem φ).system H (history (mkTr s Xp Y J u mv Dy true) H) := by
              have hhyH := hy H (by simp [t, H, targetIdx]) hhy
              have : history y H = history (mkTr s Xp Y J u mv Dy true) H := funext fun r =>
                congrFun hheqY ⟨r.val, by simp [H] at r ⊢; omega⟩
              rwa [← this]
            rcases (rawSystem_guard_iff φ _ _ _ _ _ _ _ _).mp hyH with hdy0 | hdyC
            · exact Or.inl hdy0
            · right
              have hnoX (a : Fin (padN n₀)) : Dy a (X' a) = false := by
                cases h : Dy a (X' a)
                · rfl
                · have hdx' : Dx a (X' a) = true := (hle ⟨dIdx n₀ m₀ a.val (X' a), by
                      have ha := a.isLt; have hbt : (X' a).toNat < 2 := (by cases X' a <;> decide)
                      simp only [t, targetIdx, guardIdx, dIdx]; omega⟩).2 (by
                    have hbt : (X' a).toNat < 2 := by cases X' a <;> decide
                    have hj : tagLen n₀ m₀ + 1 ≤ dIdx n₀ m₀ a.val (X' a) ∧ dIdx n₀ m₀ a.val (X' a) < guardIdx n₀ m₀ := by
                      simp [dIdx, guardIdx]; omega
                    simp only [Signs.graph, witnessSigns, t, show targetIdx n₀ m₀ ≠ guardIdx n₀ m₀ by simp [targetIdx],
                      show ¬ (dIdx n₀ m₀ a.val (X' a) < tagLen n₀ m₀ ∨ dIdx n₀ m₀ a.val (X' a) = mIdx n₀ m₀) by
                        simp [dIdx, mIdx]; omega, ↓reduceIte, hj, and_self, ↓reduceDIte]
                    have hs : dIdx n₀ m₀ a.val (X' a) - (tagLen n₀ m₀ + 1) = 2 * a.val + (X' a).toNat := by simp [dIdx]; omega
                    simp [hs, show (2 * a.val + (X' a).toNat) / 2 = a.val by omega,
                      show (2 * a.val + (X' a).toNat) % 2 = (X' a).toNat by omega]) h
                  rw [hdx0 a (X' a)] at hdx'; cases hdx'
              cases hs : s with
              | true =>
                let j0 : Fin (padN n₀) := ⟨binaryValue J, binary_bound J⟩
                have h1 := hnoX j0
                rw [hdyC j0 (X' j0)] at h1
                simp [patternBit, hs, j0] at h1
              | false =>
                have hXeq : Xp = X' := funext fun a => by
                  have h1 := hnoX a
                  rw [hdyC a (X' a)] at h1
                  simp [patternBit, hs] at h1
                  cases xa : Xp a <;> cases x'a : X' a <;> simp_all
                refine ⟨rfl, ?_⟩
                obtain ⟨Z, hZ⟩ := hX Y
                exact ⟨Z, by
                  convert hZ using 2; congr 1; funext a; rw [hXeq]; simp [X', a.isLt]⟩
          · exact Or.inr ⟨hsf, hZ⟩
        · refine Or.inr ⟨hmt, ?_⟩
          rwa [← parityPrefix_congr (u := mkTr s Xp Y J u mv Dx (x H)) (v := mkTr s Xp Y J u mv Dy true) _ (fun r hr => by
            simp only [mkTr, show ¬ r = mIdx n₀ m₀ by simp [mIdx]; omega,
              show ¬ (tagLen n₀ m₀ + 1 ≤ r ∧ r < guardIdx n₀ m₀) by omega,
              show ¬ r = guardIdx n₀ m₀ by simp [guardIdx]; omega, ↓reduceIte, ↓reduceDIte])]
  · rintro ⟨G, hRV, hle⟩
    obtain ⟨_, _, hGq⟩ := e6_budget_lower_and_structure hRV
    have hGe := hGq hle
    let X' : Transcript (padN n₀) := fun i => G.negative t ⟨dIdx n₀ m₀ i.val true, by simp [t, targetIdx, guardIdx, dIdx]⟩
    refine ⟨fun i => X' ⟨i.val, i.isLt.trans_le (le_padN n₀)⟩, fun Y => ?_⟩
    let J0 : Transcript (logPad n₀) := fun _ => false
    let x := mkTr false X' Y J0 false false (fun _ _ => false) true
    let y := mkTr false X' Y J0 false false (patternBit false X' J0) true
    have hloc : LocalLE G.graph t (history x t) (history y t) := by
      have hGe' : G.graph = (witnessSigns n₀ m₀ X').graph := hGe
      rw [hGe']
      intro k
      by_cases hd : tagLen n₀ m₀ + 1 ≤ k.val ∧ k.val < guardIdx n₀ m₀
      · let off := k.val - (tagLen n₀ m₀ + 1)
        let a : Fin (padN n₀) := ⟨off / 2, by simp [off, guardIdx] at hd ⊢; omega⟩
        let b : Bool := (off % 2 == 1)
        have hkd : k.val = dIdx n₀ m₀ a.val b := by
          simp only [dIdx, a, b, off]
          have : ∀ t : Nat, 2 * (t / 2) + (t % 2 == 1).toNat = t := fun t => by rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h] <;> omega
          have := this (k.val - (tagLen n₀ m₀ + 1)); omega
        have hyk : history y t k = decide (b = !X' a) := by
          dsimp only [history, y]
          rw [show (⟨k.val, k.isLt.trans t.isLt⟩ : Fin (totalQueries n₀ m₀)) = ⟨dIdx n₀ m₀ a.val b, by rw [← hkd]; exact k.isLt.trans t.isLt⟩ from Fin.ext hkd, mkTr_d]
          rfl
        refine ⟨fun hp _ => by
          exfalso
          simp only [Signs.graph, witnessSigns, t, show targetIdx n₀ m₀ ≠ guardIdx n₀ m₀ by simp [targetIdx], ↓reduceIte,
            decide_eq_true_eq] at hp
          rcases hp with h | h | h
          · omega
          · simp [mIdx] at h; omega
          · omega,
          fun hn hq => by
            exfalso
            rw [hyk, decide_eq_true_eq] at hq
            simp only [Signs.graph, witnessSigns, t, show targetIdx n₀ m₀ ≠ guardIdx n₀ m₀ by simp [targetIdx], ↓reduceIte,
              show ¬ (k.val < tagLen n₀ m₀ ∨ k.val = mIdx n₀ m₀) by simp [mIdx]; omega,
              hd, and_self, ↓reduceDIte, decide_eq_true_eq] at hn
            have hb1 : (off % 2 == 1) = !X' a := hq
            have hb2 : off % 2 = (X' a).toNat := hn
            cases hxa : X' a <;> rw [hxa] at hb1 hb2 <;> simp at hb1 hb2 <;> omega⟩
      · have hxy : history x t k = history y t k := by simp only [history, x, y, mkTr, hd, ↓reduceDIte]
        exact ⟨fun _ hp => hxy ▸ hp, fun _ hq => hxy.symm ▸ hq⟩
    have hres := hRV t x y
      (certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun _ => Or.inl fun _ _ => rfl))
      (certifiedBefore_target φ _ _ _ _ _ _ _ _ (fun _ => Or.inr fun _ _ => rfl))
      hloc ((rawSystem_target_iff φ _ _ _ _ _ _ _ _).mpr ⟨rfl, Or.inl ⟨rfl, Or.inl fun _ _ => rfl⟩⟩)
    rcases ((rawSystem_target_iff φ _ _ _ _ _ _ _ _).mp hres).2 with ⟨_, hz | ⟨_, hZ⟩⟩ | ⟨hm, _⟩
    · obtain ⟨a, b, hb⟩ := pattern_nonzero (n₀ := n₀) false X' J0
      rw [hz a b] at hb; cases hb
    · exact hZ
    · cases hm

/-! ### 4. Uniform `BitEmit` emission of `rawSystem` and `budget` -/

theorem e6_rawSystem_writes {A : Type} {s : A → List Bool} {n₀ m₀ r₀ : A → Nat}
    (hn : Counts s n₀) (hm : Counts s m₀) (hr : Counts s r₀)
    (φ : ∀ a, UnboundedFormula (Fin (n₀ a + (m₀ a + r₀ a))))
    (hφ : Writes s (fun a => encodeFormula (φ a))) :
    Writes s (fun a => (rawSystem (φ a)).encode) := by
  have hlog : Counts s (fun a => logPad (n₀ a)) := by
    have hc := hn.clog
    have hlt := hc.lt (Counts.constant s 1)
    exact ((hlt.weight (Counts.constant s 1)).add (hlt.not.weight hc)).same fun a => by
      simp only [logPad]; by_cases h : Nat.clog 2 (n₀ a) < 1 <;> simp [h] <;> omega
  have hcap : Counts s (fun a => 2 * n₀ a + 2) := ((Counts.constant s 2).mul hn).add (Counts.constant s 2)
  have hpad : Counts s (fun a => padN (n₀ a)) := hlog.binaryPower hcap (fun a => padN_le (n₀ a))
  have htag : Counts s (fun a => tagLen (n₀ a) (m₀ a)) :=
    ((((Counts.constant s 1).add hpad).add hm).add hlog).add (Counts.constant s 1)
  have hguard : Counts s (fun a => guardIdx (n₀ a) (m₀ a)) :=
    (htag.add (Counts.constant s 1)).add ((Counts.constant s 2).mul hpad)
  have htgt : Counts s (fun a => targetIdx (n₀ a) (m₀ a)) := hguard.add (Counts.constant s 1)
  have htot : Counts s (fun a => totalQueries (n₀ a) (m₀ a)) := htgt.add (Counts.constant s 1)
  -- Helper emitting `encodeFormula (dataZeroFormula n₀ m₀ arity _)`.
  let mkDataZero : ∀ {B : Type} {t : B → List Bool} {nb mb : B → Nat}
      (hnb : Counts t nb) (hmb : Counts t mb) (hpadB : Counts t (fun b => padN (nb b)))
      (htagB : Counts t (fun b => tagLen (nb b) (mb b))),
      Writes t (fun b => [true, false, false] ++ unary (padN (nb b)) ++
        (List.finRange (padN (nb b))).flatMap fun i =>
          [true, false, false] ++ unary 2 ++
            (([false, true, true] ++ ([false, true, false] ++ unary (dIdx (nb b) (mb b) i.val false))) ++
             ([false, true, true] ++ ([false, true, false] ++ unary (dIdx (nb b) (mb b) i.val true))))) := by
    intro B t nb mb hnb hmb hpadB htagB
    let p := fun b => padN (nb b)
    have ci := Counts.column t p
    have rtag := htagB.row p
    have d0 := ((rtag.add (Counts.constant _ 1)).add ((Counts.constant _ 2).mul ci)).add (Counts.constant _ 0)
    have d1 := ((rtag.add (Counts.constant _ 1)).add ((Counts.constant _ 2).mul ci)).add (Counts.constant _ 1)
    have n0 := (Writes.fixed _ [false, true, true]).append ((Writes.fixed _ [false, true, false]).append d0.unary)
    have n1 := (Writes.fixed _ [false, true, true]).append ((Writes.fixed _ [false, true, false]).append d1.unary)
    have body := (Writes.fixed _ ([true, false, false] ++ unary 2)).append (n0.append n1)
    exact ((Writes.fixed _ [true, false, false]).append hpadB.unary).append
      (Writes.rows hpadB _ (body.eq fun z => by simp [dIdx]))
  -- Helper emitting `encodeFormula (guardFormula n₀ m₀ r₀)`.
  have hguardForm : Writes s (fun a => encodeFormula (guardFormula (n₀ a) (m₀ a) (r₀ a))) := by
    let p := fun a => padN (n₀ a)
    have hd0 := mkDataZero hn hm hpad htag
    have ci := Counts.column s p
    have rlog := hlog.row p
    have rpad := hpad.row p
    have rm := hm.row p
    have rtag := htag.row p
    have rcap := hcap.row p
    have hmatch : Writes (rowInput s p) (fun z => encodeFormula (matchJFormula (n₀ z.1) (m₀ z.1) (r₀ z.1) z.2.val)) := by
      let lf := fun z : Rows p => logPad (n₀ z.1)
      have cr := Counts.column (rowInput s p) lf
      have rrlog := rlog.row lf
      have rrcap := rcap.row lf
      have e1 := (rrlog.sub (Counts.constant _ 1)).sub cr
      have e2 := rrlog.sub cr
      have p1 := e1.binaryPower rrcap fun u =>
        (Nat.pow_le_pow_right (by decide) (by omega)).trans (padN_le (n₀ u.1.1))
      have p2 := e2.binaryPower rrcap fun u =>
        (Nat.pow_le_pow_right (by decide) (by omega)).trans (padN_le (n₀ u.1.1))
      have hbit := p1.le ((ci.row lf).mod p2)
      have jaddr := (((Counts.constant _ 1).add (rpad.row lf)).add (rm.row lf)).add cr
      have wire := (Writes.fixed _ [false, true, false]).append jaddr.unary
      have lit := Writes.branch hbit wire ((Writes.fixed _ [false, true, true]).append wire)
      refine (((Writes.fixed _ [true, false, false]).append rlog.unary).append
        (Writes.rows rlog (fun z (r : Fin (logPad (n₀ z.1))) =>
          if decide (2 ^ (logPad (n₀ z.1) - 1 - r.val) ≤ z.2.val % 2 ^ (logPad (n₀ z.1) - r.val)) = true then
            [false, true, false] ++ unary (1 + padN (n₀ z.1) + m₀ z.1 + r.val)
          else [false, true, true] ++ ([false, true, false] ++ unary (1 + padN (n₀ z.1) + m₀ z.1 + r.val))) lit)).eq fun z => ?_
      have hbt : ∀ (l i r : Nat) (hr : r < l),
          binaryTranscript l i ⟨r, hr⟩ = decide (2 ^ (l - 1 - r) ≤ i % 2 ^ (l - r)) := by
        intro l; induction l with
        | zero => intro _ _ hr; omega
        | succ l ihl =>
          intro i r hr
          cases r with
          | zero => simp [binaryTranscript]
          | succ r =>
            change binaryTranscript (l + 1) i (Fin.succ ⟨r, by omega⟩) = _
            simp only [binaryTranscript, Fin.cases_succ, ihl i r (by omega), Nat.succ_sub_succ_eq_sub,
              show l - 0 - (r + 1) = l - 1 - r by omega]
      simp only [matchJFormula, encodeFormula]
      congr 1; apply congrArg List.flatten; apply List.map_congr_left; intro r _
      simp [hbt _ _ r.val r.isLt, jIdx]; split_ifs <;> rfl
    have mkPat (b : Bool) : Writes (rowInput s p) (fun z => encodeFormula (patternFormula (n₀ z.1) (m₀ z.1) (r₀ z.1) z.2 b)) := by
      have sW := (Writes.fixed (rowInput s p) [false, true, false]).append (Counts.constant _ 0).unary
      have nsW := (Writes.fixed _ [false, true, true]).append sW
      have xW := (Writes.fixed _ [false, true, false]).append ((Counts.constant _ 1).add ci).unary
      have normW : Writes (rowInput s p) (fun z => if b then
          [false, true, true] ++ ([false, true, false] ++ unary (1 + z.2.val))
          else [false, true, false] ++ unary (1 + z.2.val)) :=
        match b with
        | true => (Writes.fixed _ [false, true, true]).append xW
        | false => xW
      have b1 := (Writes.fixed _ ([true, false, false] ++ unary 2)).append (sW.append hmatch)
      have b2 := (Writes.fixed _ ([true, false, false] ++ unary 2)).append (nsW.append normW)
      exact ((Writes.fixed _ ([true, false, true] ++ unary 2)).append (b1.append b2)).eq fun z => by
        cases b <;> simp [patternFormula, UnboundedFormula.select, UnboundedFormula.either,
          UnboundedFormula.both, encodeFormula, sIdx, xIdx, show List.finRange 2 = [0, 1] from rfl,
          List.append_assoc]
    have mkAgree (b : Bool) : Writes (rowInput s p) (fun z =>
        encodeFormula (UnboundedFormula.agree
          (.input ⟨dIdx (n₀ z.1) (m₀ z.1) z.2.val b, by
              have hzi : z.2.val < padN (n₀ z.1) := z.2.isLt
              have hb2 : b.toNat < 2 := (by cases b <;> decide)
              simp only [guardIdx, dIdx]; omega⟩)
          (patternFormula (n₀ z.1) (m₀ z.1) (r₀ z.1) z.2 b))) := by
      have daddr := ((rtag.add (Counts.constant _ 1)).add ((Counts.constant _ 2).mul ci)).add (Counts.constant _ b.toNat)
      have dW := (Writes.fixed _ [false, true, false]).append daddr.unary
      have pW := mkPat b
      have ndW := (Writes.fixed _ [false, true, true]).append dW
      have npW := (Writes.fixed _ [false, true, true]).append pW
      have b1 := (Writes.fixed _ ([true, false, false] ++ unary 2)).append (dW.append pW)
      have b2 := (Writes.fixed _ ([true, false, false] ++ unary 2)).append (ndW.append npW)
      exact ((Writes.fixed _ ([true, false, true] ++ unary 2)).append (b1.append b2)).eq fun z => by
        simp [UnboundedFormula.agree, UnboundedFormula.either, UnboundedFormula.both, encodeFormula,
          dIdx, show List.finRange 2 = [0, 1] from rfl, List.append_assoc]
    let pairF : (a : A) → Fin (p a) → List Bool := fun a i =>
      [true, false, false] ++ unary 2 ++
        (encodeFormula ((UnboundedFormula.input ⟨dIdx (n₀ a) (m₀ a) i.val false, by
            have : i.val < padN (n₀ a) := i.isLt; simp only [guardIdx, dIdx, Bool.toNat_false]; omega⟩).agree
          (patternFormula (n₀ a) (m₀ a) (r₀ a) i false)) ++
         encodeFormula ((UnboundedFormula.input ⟨dIdx (n₀ a) (m₀ a) i.val true, by
            have : i.val < padN (n₀ a) := i.isLt; simp only [guardIdx, dIdx, Bool.toNat_true]; omega⟩).agree
          (patternFormula (n₀ a) (m₀ a) (r₀ a) i true)))
    have pairW : Writes (rowInput s p) (fun z => pairF z.1 z.2) :=
      (Writes.fixed _ ([true, false, false] ++ unary 2)).append ((mkAgree false).append (mkAgree true))
    have hpadP : Counts s p := hpad
    have dEqC := ((Writes.fixed _ [true, false, false]).append hpad.unary).append (Writes.rows hpadP pairF pairW)
    exact ((Writes.fixed _ ([true, false, true] ++ unary 2)).append (hd0.append dEqC)).eq fun a => by
      simp [guardFormula, dataZeroFormula, pairF, p, UnboundedFormula.either, UnboundedFormula.both,
        encodeFormula, show List.finRange 2 = [0, 1] from rfl, List.append_assoc, List.flatMap]
  -- Helper emitting `encodeCircuit (targetCircuit (φ a))`.
  have htgtCirc : Writes s (fun a => encodeCircuit (targetCircuit (φ a))) := by
    let gc := fun a => tagLen (n₀ a) (m₀ a) + 1
    have hgc : Counts s gc := htag.add (Counts.constant s 1)
    have har := htgt.add hr
    have cg := Counts.column s gc
    have rk := htag.row gc
    have rar := har.row gc
    have rn := hn.row gc
    have rm := hm.row gc
    have rpad := hpad.row gc
    have rguard := hguard.row gc
    have rtgt := htgt.row gc
    have isPar := cg.lt rk
    have isZero := cg.equal (Counts.constant _ 0)
    have g0 := (Writes.fixed _ [false, true, false]).append (Counts.constant (rowInput s gc) 0).unary
    have prevW := (Writes.fixed _ [false, true, false]).append (rar.add (cg.sub (Counts.constant _ 1))).unary
    have curW := (Writes.fixed _ [false, true, false]).append cg.unary
    have nprevW := (Writes.fixed _ [false, true, true]).append prevW
    have ncurW := (Writes.fixed _ [false, true, true]).append curW
    have xor1 := (Writes.fixed _ ([true, false, false] ++ unary 2)).append (nprevW.append curW)
    have xor2 := (Writes.fixed _ ([true, false, false] ++ unary 2)).append (prevW.append ncurW)
    have gSucc := (Writes.fixed _ ([true, false, true] ++ unary 2)).append (xor1.append xor2)
    have parW := Writes.branch isZero g0 gSucc
    -- Last gate `g = k`:
    have hWire := (Writes.fixed _ [false, true, false]).append rguard.unary
    have mWire := (Writes.fixed _ [false, true, false]).append rk.unary
    have nmWire := (Writes.fixed _ [false, true, true]).append mWire
    have sWire := (Writes.fixed _ [false, true, false]).append (Counts.constant (rowInput s gc) 0).unary
    have nsWire := (Writes.fixed _ [false, true, true]).append sWire
    have parWire := (Writes.fixed _ [false, true, false]).append (rar.add (rk.sub (Counts.constant _ 1))).unary
    have d0W := mkDataZero rn rm rpad rk
    let mapFn (z : Rows gc) (a : Nat) : Nat :=
      if a < n₀ z.1 then 1 + a
      else if a < n₀ z.1 + m₀ z.1 then 1 + padN (n₀ z.1) + (a - n₀ z.1)
      else targetIdx (n₀ z.1) (m₀ z.1) + (a - (n₀ z.1 + m₀ z.1))
    have hmap : MapIndex (rowInput s gc) mapFn := by
      intro X t f hf idx hidx
      have n' := rn.pull f hf
      have m' := rm.pull f hf
      have p' := rpad.pull f hf
      have tg' := rtgt.pull f hf
      have c1 := hidx.lt n'
      have c2 := hidx.lt (n'.add m')
      have v1 := (Counts.constant t 1).add hidx
      have v2 := ((Counts.constant t 1).add p').add (hidx.sub n')
      have v3 := tg'.add (hidx.sub (n'.add m'))
      exact ((c1.weight v1).add (c1.not.weight ((c2.weight v2).add (c2.not.weight v3)))).same fun x => by
        dsimp only [mapFn]; split_ifs <;> simp at * <;> omega
    have phiW := Rewire.writer hmap (hφ.row gc)
    have nsPhi := (Writes.fixed _ ([true, false, false] ++ unary 2)).append (nsWire.append phiW)
    have d0Or := (Writes.fixed _ ([true, false, true] ++ unary 2)).append (d0W.append nsPhi)
    have m0Br := (Writes.fixed _ ([true, false, false] ++ unary 2)).append (nmWire.append d0Or)
    have m1Br := (Writes.fixed _ ([true, false, false] ++ unary 2)).append (mWire.append parWire)
    have comb := (Writes.fixed _ ([true, false, false] ++ unary 2)).append
      (hWire.append ((Writes.fixed _ ([true, false, true] ++ unary 2)).append (m0Br.append m1Br)))
    have gates := Writes.rows hgc (fun a g => encodeFormula ((targetCircuit (φ a)).gate g))
      ((Writes.branch isPar parW comb).eq fun z => by
        dsimp only [targetCircuit]
        by_cases hg : z.2.val < tagLen (n₀ z.1) (m₀ z.1)
        · rcases z with ⟨za, ⟨gv, hglt⟩⟩
          simp only [hg, decide_true, ↓reduceIte, ↓reduceDIte]
          cases gv with
          | zero => simp [parityGate, encodeFormula]
          | succ g' =>
            simp [parityGate, UnboundedFormula.xor, UnboundedFormula.either, UnboundedFormula.both,
              encodeFormula, show List.finRange 2 = [0, 1] from rfl, List.append_assoc]
        · have hgeq : z.2.val = tagLen (n₀ z.1) (m₀ z.1) := by have := z.2.isLt; dsimp [gc] at this; omega
          simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
          have hce : ∀ {u v : Nat} (e : u = v) (f : UnboundedFormula (Fin (targetIdx (n₀ z.1) (m₀ z.1) + r₀ z.1 + u))),
              encodeFormula (cast (congrArg (fun d => UnboundedFormula (Fin (targetIdx (n₀ z.1) (m₀ z.1) + r₀ z.1 + d))) e) f) =
                encodeFormula f := by rintro _ _ rfl _; rfl
          rw [hce hgeq.symm]
          have hrew : Rewire.run (mapFn z) .tag (encodeFormula (φ z.1)) =
              encodeFormula ((φ z.1).renameInputs (phiRoute (n₀ z.1) (m₀ z.1) (r₀ z.1))) := by
            rw [← code_fin, ← List.append_nil (code Fin.val _), Rewire.run_code]
            simp only [Rewire.run, List.append_nil, ← code_fin, code_rename]
            congr 1; funext a; dsimp only [Function.comp_def, mapFn, phiRoute, xIdx, yIdx]; split_ifs <;> rfl
          rw [hrew]
          simp [dataZeroFormula, UnboundedFormula.both, UnboundedFormula.either, encodeFormula,
            mIdx, sIdx, show List.finRange 2 = [0, 1] from rfl, List.append_assoc, List.flatMap])
    exact ((hgc.unary.append (har.add htag).unary).append gates).eq fun a => by
      simp [encodeCircuit, encodeFields, targetCircuit, gc, List.append_assoc]
  -- Assemble the `totalQueries` circuits of `rawSystem`.
  refine rawSystem_encode_writes htot hr (fun a i => (rawSystem (φ a)).verify i) ?_
  have ci := Counts.column s (fun a => totalQueries (n₀ a) (m₀ a))
  have rr := hr.row (fun a => totalQueries (n₀ a) (m₀ a))
  have rg := hguard.row (fun a => totalQueries (n₀ a) (m₀ a))
  have rt := htgt.row (fun a => totalQueries (n₀ a) (m₀ a))
  have isH := ci.equal rg
  have isT := ci.equal rt
  have cH := ((Writes.fixed _ (unary 1)).append (ci.add rr).unary).append
    (hguardForm.row (fun a => totalQueries (n₀ a) (m₀ a)))
  have cT := htgtCirc.row (fun a => totalQueries (n₀ a) (m₀ a))
  have c1 := ((Writes.fixed _ (unary 1)).append (ci.add rr).unary).append (Writes.fixed _ [false, false, true])
  refine (Writes.branch isH cH (Writes.branch isT cT c1)).eq fun z => ?_
  by_cases h1 : z.2.val = guardIdx (n₀ z.1) (m₀ z.1)
  · have hv : (rawSystem (φ z.1)).verify z.2 =
        cast (congrArg BooleanCircuit (show guardIdx (n₀ z.1) (m₀ z.1) + r₀ z.1 = z.2.val + (rawSystem (φ z.1)).witnessBits from congrArg (· + r₀ z.1) h1.symm))
          (BooleanCircuit.ofFormula (guardFormula (n₀ z.1) (m₀ z.1) (r₀ z.1))) := by
      dsimp only [rawSystem]; rw [dite_eq_left h1]
    change (if decide (z.2.val = guardIdx (n₀ z.1) (m₀ z.1)) = true then _ else _) = encodeCircuit ((rawSystem (φ z.1)).verify z.2)
    rw [decide_eq_true h1, ite_eq_left rfl, hv]
    rw [encodeCircuit_cast (show guardIdx (n₀ z.1) (m₀ z.1) + r₀ z.1 = z.2.val + (rawSystem (φ z.1)).witnessBits by dsimp [rawSystem]; omega)]
    simp [encodeCircuit, encodeFields, BooleanCircuit.ofFormula, h1, List.append_assoc,
      List.finRange_succ, List.finRange_zero, List.flatMap_cons, List.flatMap_nil]
  · by_cases h2 : z.2.val = targetIdx (n₀ z.1) (m₀ z.1)
    · have hv : (rawSystem (φ z.1)).verify z.2 =
          cast (congrArg BooleanCircuit (show targetIdx (n₀ z.1) (m₀ z.1) + r₀ z.1 = z.2.val + (rawSystem (φ z.1)).witnessBits from congrArg (· + r₀ z.1) h2.symm))
            (targetCircuit (φ z.1)) := by
        dsimp only [rawSystem]; rw [dite_eq_right h1, dite_eq_left h2]
      change (if decide (z.2.val = guardIdx (n₀ z.1) (m₀ z.1)) = true then _ else if decide (z.2.val = targetIdx (n₀ z.1) (m₀ z.1)) = true then _ else _) =
        encodeCircuit ((rawSystem (φ z.1)).verify z.2)
      rw [decide_eq_false h1, ite_eq_right Bool.false_ne_true, decide_eq_true h2, ite_eq_left rfl, hv]
      rw [encodeCircuit_cast (show targetIdx (n₀ z.1) (m₀ z.1) + r₀ z.1 = z.2.val + (rawSystem (φ z.1)).witnessBits by dsimp [rawSystem]; omega)]
    · have hv : (rawSystem (φ z.1)).verify z.2 = BooleanCircuit.constant (z.2.val + r₀ z.1) true := by
        dsimp only [rawSystem]; rw [dite_eq_right h1, dite_eq_right h2]
      change (if decide (z.2.val = guardIdx (n₀ z.1) (m₀ z.1)) = true then _ else if decide (z.2.val = targetIdx (n₀ z.1) (m₀ z.1)) = true then _ else _) =
        encodeCircuit ((rawSystem (φ z.1)).verify z.2)
      rw [decide_eq_false h1, ite_eq_right Bool.false_ne_true, decide_eq_false h2, ite_eq_right Bool.false_ne_true, hv]
      simp [encodeCircuit, encodeFields, BooleanCircuit.constant, BooleanCircuit.ofFormula,
        encodeFormula, List.append_assoc, List.finRange_succ, List.finRange_zero,
        List.flatMap_cons, List.flatMap_nil]

end E6

theorem minCertGraph_sigmaThree_hard {L : List Bool → Prop} (hL : InSigmaThree L) :
    ManyOneReduces L MinCertGraph := by
  obtain ⟨px, py, pz, φ, hC, hiff⟩ := sigmaThree_qbf hL
  let idW := Writes.input (id : List Bool → List Bool)
  have hpx := idW.length.eval px
  have hpy := idW.length.eval py
  have hpz := idW.length.eval pz
  have hraw := E6.e6_rawSystem_writes hpx hpy hpz φ (Writes.from_function hC id)
  have hlog : Counts id (fun w => E6.logPad (px.eval w.length)) := by
    have hc := hpx.clog; have hlt := hc.lt (Counts.constant id 1)
    exact ((hlt.weight (Counts.constant id 1)).add (hlt.not.weight hc)).same fun w => by
      simp only [E6.logPad]; by_cases h : Nat.clog 2 (px.eval w.length) < 1 <;> simp [h] <;> omega
  have hpad : Counts id (fun w => E6.padN (px.eval w.length)) :=
    hlog.binaryPower (((Counts.constant id 2).mul hpx).add (Counts.constant id 2)) (fun w => E6.padN_le (px.eval w.length))
  have htag := ((((Counts.constant id 1).add hpad).add hpy).add hlog).add (Counts.constant id 1)
  have hgb := (Counts.constant id 2).mul ((((Counts.constant id 3).mul hpad).add (Counts.constant id 1)).add hlog)
  have htb := ((Counts.constant id 2).mul htag).add (Counts.constant id 3)
  have hbud : Counts id (fun w => E6.budget (px.eval w.length) (py.eval w.length)) :=
    (hgb.add htb).add hpad
  obtain ⟨G, hG⟩ := mkFrame hraw (encodeNat_writes hbud)
  refine ⟨G, fun w => ?_⟩
  have hGw : G.generate w = frame (E6.rawSystem (φ w)).encode (encodeNat (E6.budget (px.eval w.length) (py.eval w.length))) := hG w
  rw [hiff w, E6.e6_budget_iff_qbf (φ w), hGw, MinCertGraph]
  have heq : frame (E6.rawSystem (φ w)).encode (encodeNat (E6.budget (px.eval w.length) (py.eval w.length))) =
      encodeMinCertQuery (E6.rawSystem (φ w)) (E6.budget (px.eval w.length) (py.eval w.length)) := rfl
  rw [heq, decodeMinCertQuery_encode]
  simp

theorem minCertGraph_sigmaThree_complete :
    InSigmaThree MinCertGraph ∧ ∀ L : List Bool → Prop, InSigmaThree L → ManyOneReduces L MinCertGraph :=
  ⟨minCertGraph_in_sigmaThree, fun _ hL => minCertGraph_sigmaThree_hard hL⟩

end NPOracle.SemanticGraph
