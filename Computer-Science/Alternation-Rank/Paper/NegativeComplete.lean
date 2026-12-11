import Paper.NegativePP
import Paper.NegativeRawDirect

namespace NPOracle.NegativeSharp

open BitEmit BitOracleCount TodaExistential.Timed SATQueryCertificate RawSATBatch ProjectionBucket

def majorityCut (n : Nat) := List.ofFn (binaryTranscript (n+2) (2^n+1))

theorem cut_exact (n : Nat) : decode (majorityCut n) = 2^n+1 := by
  rw [majorityCut,decode_transcript,binaryValue_encode,Nat.mod_eq_of_lt]
  rw [pow_add]
  have := Nat.two_pow_pos n
  omega

theorem cut_writer (p : Polynomial Nat) :
    Writes (id : List Bool → List Bool) (fun w => majorityCut (p.eval w.length)) := by
  have n := (Writes.input (id : List Bool → List Bool)).length.eval p
  have wide := n.add (Counts.constant _ 2)
  have total := sum_writer wide (two_pow_writer wide n) (lowBits_of_counts wide (Counts.constant _ 1))
  refine (total.map BitEmit.reverse).eq fun w => ?_
  rw [← bits,List.reverse_reverse]
  rfl

theorem framed (D : Output) (w k : List Bool) :
    threshold D (frame w k) ↔ decode k ≤ flips D w := by
  have split : CountAccess.argument (frame w k) = w ++ k ∧
      CountAccess.index (frame w k) = w.length := by
    simp [frame,List.append_assoc,CountAccess.argument_eq,CountAccess.index_eq]
  simp [threshold,instanceWord,cutWord,split]

theorem circuit_threshold {w : List Bool} {q : Σ n, BooleanCircuit n}
    (h : BinaryResidue.readParityCircuit w = some q) (bits : List Bool) :
    threshold NegativeRaw.D0 (frame w bits) ↔
      RankAtLeast (CompleteNegative q.1) q.2.eval (topSystem q.1) (decode bits) := by
  rw [framed,NegativeRaw.flips0 h]
  have rank := complete_negative_change_count q.1 q.2.eval
  constructor
  · intro le
    obtain ⟨_,_,levels⟩ := rank_levels rank
    have step := levels ⟨decode bits,Nat.lt_succ_of_le le⟩
    exact rank_monotone step.2.1 step.2.2.1
  · exact rank.2 _

theorem exact_value {w : List Bool} {q : Σ n, BooleanCircuit n}
    (h : BinaryResidue.readParityCircuit w = some q) :
    IsRank (CompleteNegative q.1) q.2.eval (topSystem q.1) (flips NegativeRaw.D0 w) := by
  rw [NegativeRaw.flips0 h]
  exact complete_negative_change_count _ _

theorem invalid_value {w : List Bool} (h : BinaryResidue.readParityCircuit w = none) :
    flips NegativeRaw.D0 w = 0 := by
  have f : word NegativeRaw.D0 w = fun _ => false := funext fun _ => NegativeRaw.invalid0 h _
  unfold flips
  rw [f]
  generalize 2 ^ NegativeRaw.D0.width w - 1 = k
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixChanges_succ,ih]

theorem complete :
    InPP (threshold NegativeRaw.D0) ∧
    ∀ L, InPP L → ∃ G : Generator, ∀ w, L w ↔ threshold NegativeRaw.D0 (G.generate w) := by
  refine ⟨threshold_pp _ NegativeRaw.uniform0,?_⟩
  rintro L ⟨p,f,hf,correct⟩
  have count := TodaVote.sharp_of_tests p (fun w => p.eval w.length) (fun _ => rfl) f hf
  obtain ⟨C,hC⟩ := NegativeRaw.reduce count
  have gen : Writes id C.generate := ⟨C,fun _ => rfl⟩
  obtain ⟨G,hG⟩ := gen.pair (cut_writer p)
  refine ⟨G,fun w => ?_⟩
  have eq : G.generate w = frame (C.generate w) (majorityCut (p.eval w.length)) := hG w
  rw [eq,framed,cut_exact,(hC w).1,correct]
  simp only [Transcript,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact Iff.rfl

theorem metric :
    InSharpP (flips NegativeRaw.D0) ∧
    ∀ f, InSharpP f → ∃ G : Generator, ∀ w,
      flips NegativeRaw.D0 (G.generate w) = 2 * f w ∧
      flips NegativeRaw.D0 (G.generate w) / 2 = f w := by
  refine ⟨NegativeRaw.sharp0,fun f hf => ?_⟩
  obtain ⟨G,hG⟩ := NegativeRaw.reduce hf
  exact ⟨G,fun w => ⟨(hG w).1,by rw [(hG w).1]; omega⟩⟩

theorem metric_bits (f : List Bool → Nat) (hf : InSharpP f) :
    ∃ G H : Generator, ∀ w,
      (BinaryResidue.readParityCircuit (G.generate w)).isSome = true ∧
      ∀ bits, decode bits = flips NegativeRaw.D0 (G.generate w) →
        decode (H.generate bits) = f w := by
  obtain ⟨G,hG⟩ := NegativeRaw.reduce hf
  have src := (Writes.input (id : List Bool → List Bool)).map BitEmit.reverse
  obtain ⟨H,hH⟩ := (src.drop (Counts.constant _ 1)).map BitEmit.reverse
  refine ⟨G,H,fun w => ⟨(hG w).2,fun bits h => ?_⟩⟩
  have eq : H.generate bits = (bits.reverse.drop 1).reverse := hH bits
  rw [eq]
  rw [(hG w).1] at h
  cases e : bits.reverse with
  | nil =>
    have z := congrArg List.reverse e
    simp only [List.reverse_reverse,List.reverse_nil] at z
    subst bits
    simp [decode] at h ⊢
    omega
  | cons b xs =>
    have z := congrArg List.reverse e
    rw [List.reverse_reverse,List.reverse_cons] at z
    rw [z,decode,List.foldl_append] at h
    change 2 * decode xs.reverse + b.toNat = 2 * f w at h
    change decode xs.reverse = f w
    cases b <;> simp at h <;> omega

end NPOracle.NegativeSharp
