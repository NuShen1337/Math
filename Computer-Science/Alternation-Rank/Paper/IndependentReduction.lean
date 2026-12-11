import Paper.EmptyRawHard
import Paper.IndependentCircuitEmit

namespace NPOracle.IndependentCircuit

open EmptyIndependent NegativeRaw BinaryResidue BitEmit ThresholdEncoding
  SATQueryCertificate TodaExistential.Timed

private theorem transport {n m : Nat} (f : Transcript n → Bool) (g : Transcript m → Bool)
    (eq : n = m) (eval : ∀ i, f (binaryTranscript n i) = g (binaryTranscript m i)) (k : Nat) :
    RankAtLeast (empty n) f (topSystem _) k ↔ RankAtLeast (empty m) g (topSystem _) k := by
  subst m
  have e : f = g := by
    funext x
    simpa only [encode_binaryValue] using eval (binaryValue x)
  rw [e]

theorem encoded_rank {n : Nat} (H : Graph n) (k : Nat) :
    let w := encodeParityCircuit ⟨n*2,compile H⟩
    EmptyRaw.language (frame w (unary k)) ↔ RankAtLeast (empty (n*2)) (output H) (topSystem _) k := by
  intro w
  have read := read_parity_circuit_encode ⟨n*2,compile H⟩
  have eq := transport (D0.eval w) (output H) (arity_of_read read)
    (fun i => (word0 read i).trans (compile_eval H _)) k
  rw [← eq]
  constructor
  · rintro ⟨v,l,h,ok⟩
    have left := congrArg NegativeSharp.instanceWord h
    have right := congrArg EmptyRaw.level h
    simp [NegativeSharp.instanceWord,EmptyRaw.level,NegativeSharp.cutWord,frame,List.append_assoc,
      CountAccess.argument_eq,CountAccess.index_eq] at left right
    subst v l
    exact ok
  · exact fun ok => ⟨w,k,rfl,ok⟩

theorem reduce : ∃ G : Generator, ∀ w, Raw.language w ↔ EmptyRaw.language (G.generate w) := by
  have src := Writes.input (id : List Bool → List Bool)
  have threshold := (Raw.parse_clock src).2.1
  obtain ⟨G,gen⟩ := Writes.branch (Raw.valid_test src) (raw_writer.pair threshold.unary)
    (Writes.fixed _ [])
  refine ⟨G,fun w => ?_⟩
  have eq := gen w
  simp only [id_eq,decide_eq_true_eq] at eq
  rw [eq]
  split
  · rename_i h
    refine Iff.trans ?_ (encoded_rank (Raw.parse w).graph (Raw.parse w).threshold).symm
    constructor
    · rintro ⟨a,rfl,ok⟩
      exact (congrArg (fun z : EmptyIndependent.Instance => RankAtLeast (empty (z.size*2))
        (output z.graph) (topSystem _) z.threshold) (Raw.parse_encode a).symm).mp ok
    · exact fun ok => ⟨_,h,ok⟩
  · rename_i h
    have no : ¬Raw.language w := by
      rintro ⟨a,rfl,_⟩
      exact h (by rw [Raw.parse_encode])
    have nil : ¬EmptyRaw.language [] := by
      rintro ⟨v,k,e,_⟩
      simp [frame,unary] at e
    simp [no,nil]

end NPOracle.IndependentCircuit
