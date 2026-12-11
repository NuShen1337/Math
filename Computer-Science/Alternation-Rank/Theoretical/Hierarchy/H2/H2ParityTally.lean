import Theoretical.Hierarchy.H2.H2ParityFilter
import Theoretical.Hierarchy.H2.H2Closure
import Theoretical.Semantic.SemanticGraphPH

namespace NPOracle.H2Lowness.ParityFilter

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch
  TodaExistential.Timed BinaryResidue ThresholdEncoding ActualRankEncoding
  ParityBatchOneQuery SemanticGraph BitOracleCount
open AdaptiveSATBlocks (readPair)

structure TwoBlock (L : List Bool → Prop) where
  p : Polynomial Nat
  q : Polynomial Nat
  test : (w : List Bool) → Transcript (p.eval w.length) → Transcript (q.eval w.length) → Bool
  correct : ∀ w, L w ↔ ∃ x, ∀ y, test w x y = true
  timed : ∀ {A : Type} {s w : A → List Bool}, Writes s w →
    ∀ (x : ∀ a, Transcript (p.eval (w a).length)) (y : ∀ a, Transcript (q.eval (w a).length)),
    Writes s (fun a => List.ofFn (x a)) → Writes s (fun a => List.ofFn (y a)) →
      Tests s (fun a => test (w a) (x a) (y a))

theorem twoBlock {L : List Bool → Prop} (h : InSigmaTwo L) : Nonempty (TwoBlock L) := by
  obtain ⟨p, q, φ, hC, hiff⟩ := sigmaTwo_qbf h
  refine ⟨⟨p, q, fun w x y => !((φ w).eval (Fin.append x y)), ?_, ?_⟩⟩
  · intro w
    simpa only [Bool.not_eq_true'] using hiff w
  · intro A s w hw x y hx hy
    have hp := hw.length.eval p
    have hq := hw.length.eval q
    have hcode : Writes s (fun a => encodeCircuit (BooleanCircuit.ofFormula (φ (w a)))) :=
      (((Writes.fixed s (unary 1)).append (hp.add hq).unary).append (hw.map hC)).eq fun a => by
        simp [encodeCircuit, encodeFields, BooleanCircuit.ofFormula, List.append_assoc,
          List.finRange_succ, List.finRange_zero, List.flatMap_cons, List.flatMap_nil]
    have hxy := (hx.append hy).eq fun a => (list_ofFn_finAppend _ _).symm
    exact (evalCircuit_tests (hp.add hq) hxy hcode).not.same fun a => by
      have hrc := readCircuit_encode (BooleanCircuit.ofFormula (φ (w a))) []
      rw [List.append_nil] at hrc
      simp only [hrc, BooleanCircuit.eval_ofFormula]

namespace TwoBlock
variable {L : List Bool → Prop} (D : TwoBlock L)

def run {n : Nat} (w : List Bool) (h : w.length ≤ n)
    (x : Transcript (D.p.eval n)) (y : Transcript (D.q.eval n)) : Bool :=
  D.test w (padCoinPrefix (nat_polynomial_eval_monotone D.p h) x)
    (padCoinPrefix (nat_polynomial_eval_monotone D.q h) y)

theorem works {n : Nat} (w : List Bool) (h : w.length ≤ n) :
    L w ↔ ∃ x, ∀ y, D.run w h x y = true := by
  rw [D.correct w]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := prefix_onto (nat_polynomial_eval_monotone D.p h) x
    exact ⟨u, fun _ => hx _⟩
  · rintro ⟨x, hx⟩
    refine ⟨padCoinPrefix (nat_polynomial_eval_monotone D.p h) x, fun y => ?_⟩
    obtain ⟨v, rfl⟩ := prefix_onto (nat_polynomial_eval_monotone D.q h) y
    exact hx v

theorem writer {A : Type} {s w : A → List Bool} {n : A → Nat}
    (hw : Writes s w) (h : ∀ a, (w a).length ≤ n a)
    (x : ∀ a, Transcript (D.p.eval (n a))) (y : ∀ a, Transcript (D.q.eval (n a)))
    (hx : Writes s (fun a => List.ofFn (x a))) (hy : Writes s (fun a => List.ofFn (y a))) :
    Tests s (fun a => D.run (w a) (h a) (x a) (y a)) :=
  D.timed hw _ _
    (prefix_writer (hw.length.eval D.p) (fun a => nat_polynomial_eval_monotone D.p (h a)) x hx)
    (prefix_writer (hw.length.eval D.q) (fun a => nat_polynomial_eval_monotone D.q (h a)) y hy)

end TwoBlock

private theorem tag_writer {A : Type} {s : A → List Bool} {k : A → Nat}
    {bits : ∀ a, Transcript (k a)} (h : Writes s (fun a => List.ofFn (bits a))) :
    Counts s (fun a => (PaddedBatch.Decode.unary (k a) (bits a)).val) := by
  have eq {n : Nat} (b : Transcript n) :
      (indexOnes.apply false (List.ofFn b)).length = (PaddedBatch.Decode.unary n b).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ, PaddedBatch.Decode.unary]
      cases e : b 0 with
      | false => exact congrArg List.length (first_ones 0 (List.ofFn (Fin.tail b)))
      | true => exact congrArg Nat.succ (ih (Fin.tail b))
  exact h.ones.same fun a => eq (bits a)

/-- The guessed threshold is shared by both tests. The first checks that
the threshold permits answers on all tapes. The second checks the run. -/
theorem discharge {B : Polynomial Nat} {full : Nat → Nat → Prop} {L : List Bool → Prop}
    (use : Uses B full L) (h : InSigmaTwo (language full)) : InSigmaTwo L := by
  obtain ⟨cap, acc, ha, spec⟩ := use
  obtain ⟨D⟩ := twoBlock h
  obtain ⟨E⟩ := twoBlock ha
  let m := fun n => cap.eval n
  let k := fun n => B.eval (m n)
  let d := fun n => code (m n) (k n)
  let e := fun n => n + 1 + n + (k n + 1)
  let ck := fun n => D.p.eval (d n) + E.p.eval (e n)
  let fst := fun n => k n + ck n
  let snd := fun n => D.q.eval (d n) + E.q.eval (e n)
  let req (n : Nat) (t : Fin (k n + 1)) := List.replicate (code (m n) t.val) true
  let inst (w : List Bool) (t : Fin (k w.length + 1)) := frame w (unary t.val)
  have hd (n : Nat) (t : Fin (k n + 1)) : (req n t).length ≤ d n := by
    have ht := Nat.le_of_lt_succ t.isLt
    simp only [req, List.length_replicate, d, code]
    gcongr
  have he (w : List Bool) (t : Fin (k w.length + 1)) : (inst w t).length ≤ e w.length := by
    simp only [inst, frame, List.length_append, unary_length, e]
    omega
  let test (w : List Bool) (x : Transcript (fst w.length)) (y : Transcript (snd w.length)) :=
    let n := w.length
    let z := readPair (m := k n) (n := ck n) x
    let t := PaddedBatch.Decode.unary (k n) z.1
    let l := readPair (m := D.p.eval (d n)) (n := E.p.eval (e n)) z.2
    let r := readPair (m := D.q.eval (d n)) (n := E.q.eval (e n)) y
    decide (t.val < k n) && (D.run (req n t) (hd n t) l.1 r.1 &&
      E.run (inst w t) (he w t) l.2 r.2)
  have sizes {A : Type} {s : A → List Bool} {n : A → Nat} (hn : Counts s n) :
      Counts s (fun a => k (n a)) ∧ Counts s (fun a => d (n a)) ∧ Counts s (fun a => e (n a)) := by
    have hm := hn.eval cap
    have hk := hm.eval B
    have one := Counts.constant s 1
    exact ⟨hk, ((hm.add hk).mul (hm.add hk)).add hm, ((hn.add one).add hn).add (hk.add one)⟩
  obtain ⟨hk, hD, hE⟩ := sizes (Writes.input (id : List Bool → List Bool)).length
  refine UniformTwo.padded (p := fst) (q := snd) (hk.add ((hD.eval D.p).add (hE.eval E.p)))
    ((hD.eval D.q).add (hE.eval E.q)) test ?_ ?_
  · intro A s w x y hw hx hy
    obtain ⟨hk', hD', hE'⟩ := sizes hw.length
    obtain ⟨ht, hz⟩ := Writes.blocks (n := fun a => ck (w a).length) hk' hx
    obtain ⟨h1, h2⟩ := Writes.blocks (n := fun a => E.p.eval (e (w a).length)) (hD'.eval D.p) hz
    obtain ⟨h3, h4⟩ := Writes.blocks (n := fun a => E.q.eval (e (w a).length)) (hD'.eval D.q) hy
    let t := fun a => PaddedBatch.Decode.unary (k (w a).length) (readPair (x a)).1
    have ht' : Counts s (fun a => (t a).val) := tag_writer ht
    have hm := hw.length.eval cap
    have hs := hm.add ht'
    have hreq : Writes s (fun a => req (w a).length (t a)) := (hs.mul hs).add hm
    exact (ht'.lt hk').and ((D.writer hreq (fun a => hd _ (t a)) _ _ h1 h3).and
      (E.writer (hw.pair ht'.unary) (fun a => he _ (t a)) _ _ h2 h4))
  · intro w
    rw [spec]
    let n := w.length
    constructor
    · rintro ⟨tag, hc, ha⟩
      let t : Fin (k n + 1) := ⟨tag.val, Nat.lt_succ_of_lt tag.isLt⟩
      obtain ⟨z, hz⟩ := PaddedBatch.Decode.unary_onto _ t
      obtain ⟨u, hu⟩ := (D.works _ (hd n t)).mp ((language_code full (m n) t).mpr hc)
      obtain ⟨v, hv⟩ := (E.works _ (he w t)).mp ha
      obtain ⟨l, hl⟩ := pair_onto_bits _ _ (u, v)
      obtain ⟨x, hx⟩ := pair_onto_bits _ _ (z, l)
      refine ⟨x, fun y => ?_⟩
      dsimp only [n] at hz
      simp only [test, hx, hz, hl, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨tag.isLt, hu _, hv _⟩
    · rintro ⟨x, hx⟩
      let z := readPair (m := k n) (n := ck n) x
      let t := PaddedBatch.Decode.unary (k n) z.1
      let l := readPair (m := D.p.eval (d n)) (n := E.p.eval (e n)) z.2
      have both (u : Transcript (D.q.eval (d n))) (v : Transcript (E.q.eval (e n))) :
          t.val < k n ∧ D.run (req n t) (hd n t) l.1 u = true ∧ E.run (inst w t) (he w t) l.2 v = true := by
        obtain ⟨y, hy⟩ := pair_onto_bits _ _ (u, v)
        have b := hx y
        simp only [test, hy, Bool.and_eq_true, decide_eq_true_eq] at b
        exact b
      refine ⟨⟨t.val, (both (fun _ => false) (fun _ => false)).1⟩, ?_, ?_⟩
      · exact (language_code full (m n) t).mp ((D.works _ (hd n t)).mpr
          ⟨l.1, fun u => (both u (fun _ => false)).2.1⟩)
      · exact (E.works _ (he w t)).mpr ⟨l.2, fun v => (both (fun _ => false) v).2.2⟩

end NPOracle.H2Lowness.ParityFilter

namespace NPOracle.H2Closure

open BitOracleCount TodaExistential.Timed H2Lowness H2Lowness.ParityFilter

/-- With single-batch parity, one fixed unary language determines whether
the H2 equality chain holds. Its definition does not depend on the PH
language being simulated. -/
theorem parity_tally_criterion (h : InBPPNPBatch parityLanguage) :
    ∃ (B : Polynomial Nat) (full : Nat → Nat → Prop),
      Tally (language full) ∧ InPiTwo (language full) ∧
      (∀ L, InPH L → Uses B full L) ∧ (H2Collapse ↔ InSigmaTwo (language full)) := by
  obtain ⟨B, full, hpi, core⟩ := parity_filter_core h
  refine ⟨B, full, fun _ hw => hw.1, hpi, fun L hl => (core L hl).1, ?_⟩
  constructor
  · intro hc
    rw [hc.2.1]
    exact hpi
  · intro hs
    exact h2_collapse_of_lower h fun L hl => discharge (core L hl).1 hs

/-- It suffices to collapse the two quantifiers on tally languages alone. -/
theorem h2_iff_tally (h : InBPPNPBatch parityLanguage) :
    H2Collapse ↔ ∀ L, Tally L → InPiTwo L → InSigmaTwo L := by
  constructor
  · intro hc L _ hp
    rw [hc.2.1]
    exact hp
  · intro ht
    obtain ⟨_, _, tally, hp, _, iff⟩ := parity_tally_criterion h
    exact iff.mpr (ht _ tally hp)

/-- At each length the covered thresholds form an initial segment.
A second-level filter only needs to retain one threshold in the upper
part of that segment. It may discard the other usable thresholds. -/
theorem parity_selection_criterion (h : InBPPNPBatch parityLanguage) :
    ∃ (tags : Polynomial Nat) (full : Nat → Nat → Prop) (base top : Nat → Nat),
      InPiTwo (language full) ∧
      (∀ m, base m ≤ top m ∧ top m < tags.eval m ∧
        ∀ t, t < tags.eval m → (full m t ↔ t ≤ top m)) ∧
      (H2Collapse ↔ ∃ chosen : Nat → Nat → Prop,
        InSigmaTwo (language chosen) ∧
        (∀ m t, chosen m t → full m t) ∧
        ∀ m, ∃ t, base m ≤ t ∧ t ≤ top m ∧ chosen m t) := by
  classical
  obtain ⟨B, full, base, hp, fits, down, core⟩ := parity_threshold_window h
  let candidates (m : Nat) := (Finset.range (B.eval m)).filter (full m)
  have mem (m t : Nat) : t ∈ candidates m ↔ t < B.eval m ∧ full m t := by
    simp only [candidates, Finset.mem_filter, Finset.mem_range]
  have ne (m : Nat) : (candidates m).Nonempty := ⟨base m, (mem _ _).mpr (fits m)⟩
  let top := fun m => (candidates m).max' (ne m)
  have last (m : Nat) := (mem m (top m)).mp (Finset.max'_mem (candidates m) (ne m))
  have below (m : Nat) : base m ≤ top m :=
    Finset.le_max' _ _ ((mem _ _).mpr (fits m))
  refine ⟨B, full, base, top, hp, fun m => ⟨below m, (last m).1, fun t ht => ?_⟩, ?_⟩
  · exact ⟨fun ft => Finset.le_max' _ _ ((mem _ _).mpr ⟨ht, ft⟩),
      fun le => down m le (last m).2⟩
  · constructor
    · intro hc
      exact ⟨full, hc.2.1.symm ▸ hp, fun _ _ ht => ht,
        fun m => ⟨base m, le_rfl, below m, (fits m).2⟩⟩
    · rintro ⟨chosen, hs, safe, hits⟩
      apply h2_collapse_of_lower h
      intro L hl
      refine discharge ((core L hl).1 chosen safe ?_) hs
      intro m
      obtain ⟨t, lo, hi, ht⟩ := hits m
      exact ⟨⟨t, hi.trans_lt (last m).1⟩, lo, ht⟩

/-- A single public-coin test on unary inputs suffices. Its verifier
is independent of the language L. No decision is required inside
the probability gap. -/
theorem parity_probe_criterion (h : InBPPNPBatch parityLanguage) :
    ∃ D : Probe, H2Collapse ↔
      ∃ pick, InSigmaTwo (language pick) ∧ D.Separates pick := by
  obtain ⟨tags, full, base, D, high, low, _, keep, _, core⟩ := parity_sampling_window h
  refine ⟨D, ?_⟩
  constructor
  · intro hc
    obtain ⟨pick, hp, sep⟩ := D.gap_pi_two
    exact ⟨pick, hc.2.1.symm ▸ hp, sep⟩
  · rintro ⟨pick, hs, sep⟩
    apply h2_collapse_of_lower h
    intro L hl
    refine discharge ((core L hl).1 pick ?_ ?_) hs
    · intro m t good
      by_contra nf
      exact sep.2 m t (low m t nf) good
    · intro m
      exact ⟨⟨base m, (keep m).1⟩, le_rfl, sep.1 m _ (high m)⟩

theorem h2_iff_probe_separation (h : InBPPNPBatch parityLanguage) :
    H2Collapse ↔ ∀ D : Probe, ∃ pick, InSigmaTwo (language pick) ∧ D.Separates pick := by
  constructor
  · intro hc D
    obtain ⟨pick, hp, sep⟩ := D.gap_pi_two
    exact ⟨pick, hc.2.1.symm ▸ hp, sep⟩
  · intro all
    obtain ⟨D, iff⟩ := parity_probe_criterion h
    exact iff.mpr (all D)

end NPOracle.H2Closure
