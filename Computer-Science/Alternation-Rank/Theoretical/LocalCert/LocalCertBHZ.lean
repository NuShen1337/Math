import Theoretical.LocalCert.LocalCertComplexityModel
import Theoretical.LocalCert.LocalCertProtocol
import Theoretical.Hierarchy.H2.H2Lowness
import Theoretical.Hierarchy.H2.H2Closure
import Theoretical.Hierarchy.Toda.TodaWordWriter
import Theoretical.Hierarchy.Toda.TodaSATPorts
import Theoretical.Hierarchy.Toda.TodaThreeBlocks
import Theoretical.Hierarchy.Advice.AdaptiveTapeXorTM

open scoped BigOperators

namespace NPOracle.LocalCert

open Polynomial StateTransition TodaExistential TodaExistential.Quantifiers BitEmit BitOracleTime BitOracleReplay BitQuerySubstitution
  SATQueryCertificate RawSATBatch ThresholdEncoding
  AdaptiveSATBlocks BinaryResidue TodaExistential.Timed
  H2Lowness H2Closure

section VerifierBridge

private def verifierMachine (V : Verifier) : Machine where
  base := V.tm
  inputAlphabet := V.input
  outputAlphabet := V.output
  queryStack := V.tm.k₀
  queryAlphabet := V.input
  calls := fun _ => false
  resume := fun _ _ => .halt

theorem verifierMachine_replay (V : Verifier) {n ticks : Nat}
    {fixed : List Bool} {x : Transcript n} {b : Bool}
    (h : V.Runs ticks fixed x b) :
    report (verifierMachine V)
      (replay (verifierMachine V) (fixed ++ List.ofFn x) (List.replicate ticks false)) = b := by
  obtain ⟨fin, ran, hstop, hout⟩ := h
  have hstep : (verifierMachine V).step (characteristic (fun _ => False)) = V.tm.step := by
    funext c; cases c with | mk l v stk => cases l <;> rfl
  have hran : Nonempty (EvalsToInTime ((verifierMachine V).step (characteristic (fun _ => False)))
      (initial (verifierMachine V) (fixed ++ List.ofFn x)) (some fin) ticks) := by
    rwa [hstep]
  have hrr := BitOracleReplay.replay_run (verifierMachine V) (fun _ => False)
    (fixed ++ List.ofFn x) ticks fin hran hstop
  have hrep : List.ofFn (run
      (BitOracleReplay.system (verifierMachine V) (fun _ => False) (fixed ++ List.ofFn x) ticks)) =
      List.replicate ticks false := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn, List.getElem_replicate]
      have hs := run_spec
        (BitOracleReplay.system (verifierMachine V) (fun _ => False) (fixed ++ List.ofFn x) ticks) ⟨i, hi⟩
      change _ = true ↔ False at hs
      cases e : run _ ⟨i, hi⟩
      · rfl
      · exact (hs.mp e).elim
  rw [hrep] at hrr
  rw [hrr]; dsimp only [BitOracleReplay.report, verifierMachine]; rw [hout]; simp

/-- `NP ⊆ AM` (with zero Arthur coins and zero error). -/
theorem np_subset_am {L : List Bool → Prop} (h : InNP L) : InAM L := by
  obtain ⟨P, hTot, hLang⟩ := h
  let M := verifierMachine P.verifier
  let Dom := Σ w : List Bool, Transcript ((0 : Polynomial Nat).eval w.length) ×
    Transcript (P.witness.eval w.length)
  let src (a : Dom) := frame (beforeInput a.1 a.2.1) (List.ofFn a.2.2)
  obtain ⟨hwr, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
    (r := fun a => List.ofFn a.2.2) (Writes.input src)
  obtain ⟨hw, _⟩ := read_frame (s := src) (w := fun a => a.1)
    (r := fun a => List.ofFn a.2.1) hwr
  have hfix : Writes src (fun a => fixedInput a.1 ++ List.ofFn a.2.2) :=
    (hw.length.unary.append hw).append hy
  have hticks : Writes src (fun a => List.replicate (P.clock.eval a.1.length) false) :=
    (Writes.digits (hw.length.eval P.clock) (fun _ _ => false) (Tests.fixed _ false)).eq fun a => by
      simp
  obtain ⟨V, hV⟩ := (Batch.result_writer M hfix hticks true).eq fun _ => rfl
  refine ⟨V, 0, P.witness, fun w => ?_⟩
  have hacc (r : Transcript ((0 : Polynomial Nat).eval w.length)) : amAccepts V 0 P.witness w r ↔ L w := by
    rw [← hLang]
    unfold amAccepts WitnessProblem.language
    refine exists_congr fun y => ?_
    have e := hV ⟨w, r, y⟩
    simp only [src] at e
    rw [e]
    obtain ⟨b, hb⟩ := hTot w y
    have hrb := verifierMachine_replay P.verifier hb
    change [report M (replay M (fixedInput w ++ List.ofFn y) (List.replicate (P.clock.eval w.length) false))] = [true] ↔ _
    rw [hrb, List.cons.injEq]
    simp only [and_true]
    constructor
    · rintro rfl; exact hb
    · intro htr
      have e1 := P.verifier.circuit_eval _ _ _ _ hb
      have e2 := P.verifier.circuit_eval _ _ _ _ htr
      exact e1.symm.trans e2
  constructor
  · intro hLw
    have : (fun r => ¬ amAccepts V 0 P.witness w r) = fun _ => False :=
      funext fun r => propext (iff_false_intro (not_not.mpr ((hacc r).mpr hLw)))
    rw [this]; simp [eventCount]
  · intro hnLw
    have : amAccepts V 0 P.witness w = fun _ => False :=
      funext fun r => propext (iff_false_intro fun hr => hnLw ((hacc r).mp hr))
    rw [this]; simp [eventCount]

/-- `AM` is closed under polynomial-time Karp (many-one) reductions. -/
theorem am_closed_many_one {L K : List Bool → Prop}
    (hred : ∃ G : Generator, ∀ w : List Bool, L w ↔ K (G.generate w)) (hK : InAM K) :
    InAM L := by
  obtain ⟨G, hG⟩ := hred
  obtain ⟨V, c, p, hVK⟩ := hK
  let B := BitMachineCompose.sizeBound (timedGenerator G)
  have hB (w : List Bool) : (G.generate w).length ≤ B.eval w.length :=
    BitMachineCompose.output_length (timedGenerator G) w
  let c' := c.comp B
  let p' := p.comp B
  have hcLe (w : List Bool) : c.eval (G.generate w).length ≤ c'.eval w.length := by
    rw [eval_comp]; exact nat_polynomial_eval_monotone c (hB w)
  have hpLe (w : List Bool) : p.eval (G.generate w).length ≤ p'.eval w.length := by
    rw [eval_comp]; exact nat_polynomial_eval_monotone p (hB w)
  let Dom := Σ w : List Bool, Transcript (c'.eval w.length) × Transcript (p'.eval w.length)
  let src (a : Dom) := frame (beforeInput a.1 a.2.1) (List.ofFn a.2.2)
  obtain ⟨hwr, hy⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
    (r := fun a => List.ofFn a.2.2) (Writes.input src)
  obtain ⟨hw, hr⟩ := read_frame (s := src) (w := fun a => a.1)
    (r := fun a => List.ofFn a.2.1) hwr
  have hgw : Writes src (fun a => G.generate a.1) := hw.map (g := G.generate) ⟨G, rfl⟩
  have hr' := prefix_writer (hgw.length.eval c) (fun a => hcLe a.1) (fun a => a.2.1) hr
  have hy' := prefix_writer (hgw.length.eval p) (fun a => hpLe a.1) (fun a => a.2.2) hy
  obtain ⟨W, hW⟩ := (((hgw.pair hr').pair hy').map (g := V.generate) ⟨V, rfl⟩)
  refine ⟨W, c', p', fun w => ?_⟩
  have hacc (r : Transcript (c'.eval w.length)) :
      amAccepts W c' p' w r ↔ amAccepts V c p (G.generate w) (padCoinPrefix (hcLe w) r) := by
    unfold amAccepts
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨padCoinPrefix (hpLe w) y, ?_⟩
      have e := hW ⟨w, r, y⟩; simp only [src] at e; rwa [e] at hy
    · rintro ⟨y, hy⟩
      obtain ⟨y', rfl⟩ := prefix_onto (hpLe w) y
      refine ⟨y', ?_⟩
      have e := hW ⟨w, r, y'⟩; simp only [src] at e; rwa [e]
  constructor
  · intro hLw
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr h => hr ((hacc r).mpr h))).trans ?_
    exact RandomQuery.prefix_bound (hcLe w) _ 3 ((hVK (G.generate w)).1 ((hG w).mp hLw))
  · intro hnLw
    refine (Nat.mul_le_mul_left 3 (eventCount_mono fun r hr => (hacc r).mp hr)).trans ?_
    exact RandomQuery.prefix_bound (hcLe w) _ 3 ((hVK (G.generate w)).2 fun hk => hnLw ((hG w).mpr hk))

theorem coam_sat_implies_am_inter_coam_sat
    (h : InAM (fun w => ¬ CircuitSATGeneratorTM.SAT w)) :
    InAMInterCoAM CircuitSATGeneratorTM.SAT :=
  ⟨np_subset_am sat_in_np, h⟩

end VerifierBridge

section BHZ

private theorem sigma_two_oracle_of_pi_two {L : List Bool → Prop} (h : InPiTwo L) :
    InSigmaTwoOracle CircuitSATGeneratorTM.SAT L := by
  obtain ⟨K, hK, q, hq⟩ := h
  obtain ⟨M, t, hM⟩ := pnp_sat hK
  let M' := BitQuerySubstitution.observe M (fun o => !(o.getD false))
  let Dom := Σ w : List Bool, Transcript ((0 : Polynomial Nat).eval w.length) × Transcript (q.eval w.length)
  let src (a : Dom) := beforeInput (beforeInput a.1 a.2.1) a.2.2
  obtain ⟨hwu, hv⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
    (r := fun a => List.ofFn a.2.2) (Writes.input src)
  obtain ⟨hw, _⟩ := read_frame (s := src) (w := fun a => a.1)
    (r := fun a => List.ofFn a.2.1) hwu
  let arg (a : Dom) := frame a.1 (List.ofFn a.2.2)
  have harg : Writes src arg := hw.pair hv
  let inLen : Polynomial Nat := 2 * (2 * X + 1 + 0) + 1 + q
  let argLen : Polynomial Nat := 2 * X + 1 + q
  have hlen (a : Dom) : (src a).length = inLen.eval a.1.length := by
    simp [src, inLen, beforeInput, frame, unary_length]; omega
  have halen (a : Dom) : (arg a).length = argLen.eval a.1.length := by
    simp [arg, argLen, frame, unary_length]; omega
  have hrun (a : Dom) : Returns M' answerBit (arg a)
      [!characteristic K (arg a)] ((t.comp argLen + 1).eval a.1.length) := by
    have hr := (hM (arg a)).observe (fun o => !(o.getD false))
    simp only [eval_add, eval_comp, eval_one, ← halen a]
    exact hr
  obtain ⟨B, clk, hB⟩ := harg.thenOracle (n := fun a : Dom => a.1.length)
    (z := fun a => [!characteristic K (arg a)]) inLen (t.comp argLen + 1) hlen hrun
  refine ⟨B, 0, q, clk, fun w => ?_⟩
  have hB' (u : Transcript ((0 : Polynomial Nat).eval w.length)) (v : Transcript (q.eval w.length)) :
      Returns B (characteristic CircuitSATGeneratorTM.SAT) (beforeInput (beforeInput w u) v)
        [!characteristic K (frame w (List.ofFn v))] (clk.eval w.length) := hB ⟨w, u, v⟩
  refine ⟨fun u v => ⟨_, hB' u v⟩, ?_⟩
  constructor
  · intro hl
    refine ⟨fun _ => false, fun v => ?_⟩
    have hnk : ¬ K (frame w (List.ofFn v)) := fun hk => (hq w).mpr ⟨v, hk⟩ hl
    simpa [characteristic, hnk] using hB' (fun _ => false) v
  · rintro ⟨u, hu⟩
    by_contra hnl
    obtain ⟨v, hv⟩ := (hq w).mp hnl
    have heq := returns_unique (hu v) (hB' u v)
    simp [characteristic, hv] at heq

private theorem sigma_two_of_pnp {K : List Bool → Prop} (hK : InPNP K) : InSigmaTwo K := by
  obtain ⟨M, t, hM⟩ := pnp_sat hK
  let K' (u : List Bool) : Prop := K (UniformTwo.word u)
  let s : List Bool → List Bool := id
  obtain ⟨hi, hrest⟩ := CountAccess.read (Writes.input s)
  have hword : Writes s UniformTwo.word := hrest.take hi
  have hrun (u : List Bool) : Returns M answerBit (UniformTwo.word u)
      [characteristic K' u] (t.eval u.length) :=
    (hM (UniformTwo.word u)).weaken (nat_polynomial_eval_monotone t (by
      simp only [UniformTwo.word, CountAccess.argument]
      exact (List.length_take_le' _ _).trans (by simp)))
  obtain ⟨B, clk, hB⟩ := hword.thenOracle (n := List.length) (z := fun u => [characteristic K' u])
    X t (fun u => by simp [s]) hrun
  refine ⟨K', ⟨_, sat_in_np, B, clk, hB⟩, 0, fun w => ?_⟩
  constructor
  · intro hw; refine ⟨fun _ => false, ?_⟩; simpa [K', UniformTwo.unframe] using hw
  · rintro ⟨u, hu⟩; simpa [K', UniformTwo.unframe] using hu

private theorem sigma_two_closed_exists {K : List Bool → Prop} (hK : InSigmaTwo K)
    (p : Polynomial Nat) :
    InSigmaTwo (fun w => ∃ u : Transcript (p.eval w.length), K (frame w (List.ofFn u))) := by
  obtain ⟨R, hR, q, hq⟩ := hK
  obtain ⟨M, t, hM⟩ := pnp_sat hR
  let zLen : Polynomial Nat := 2 * X + 1 + p
  let r : Polynomial Nat := p + q.comp zLen
  let argLen : Polynomial Nat := 2 * zLen + 1 + q.comp zLen
  let pack (z : List Bool) : List Bool :=
    let w := UniformTwo.word z
    let tail := (CountAccess.argument z).drop (CountAccess.index z)
    let u := tail.take (p.eval w.length)
    let v := (tail.drop (p.eval w.length)).take ((q.comp zLen).eval w.length)
    frame (frame w u) v
  let R' (z : List Bool) : Prop := R (pack z)
  obtain ⟨hi, hrest⟩ := CountAccess.read (Writes.input (id : List Bool → List Bool))
  have hw : Writes id UniformTwo.word := hrest.take hi
  have htail := hrest.drop hi
  have hp := hw.length.eval p
  have hq' := hw.length.eval (q.comp zLen)
  have hu := htail.take hp
  have hv := (htail.drop hp).take hq'
  have hpack : Writes id pack := (hw.pair hu).pair hv
  have hpack_len (z : List Bool) : (pack z).length ≤ argLen.eval z.length := by
    have hrest_le : (CountAccess.argument z).length ≤ z.length := by
      simp [CountAccess.argument]
    have hw_le : (UniformTwo.word z).length ≤ z.length :=
      (List.length_take_le' _ _).trans hrest_le
    have hp_le := nat_polynomial_eval_monotone p hw_le
    have hq_le := nat_polynomial_eval_monotone (q.comp zLen) hw_le
    have hu_le : ((CountAccess.argument z).drop (CountAccess.index z) |>.take (p.eval (UniformTwo.word z).length)).length ≤ p.eval z.length :=
      (List.length_take_le _ _).trans hp_le
    have hv_le : (((CountAccess.argument z).drop (CountAccess.index z) |>.drop (p.eval (UniformTwo.word z).length)).take ((q.comp zLen).eval (UniformTwo.word z).length)).length ≤ (q.comp zLen).eval z.length :=
      (List.length_take_le _ _).trans hq_le
    simp only [pack, argLen, zLen, frame, List.length_append, unary_length, eval_add, eval_mul,
      eval_ofNat, eval_X, eval_one, eval_comp] at *
    omega
  obtain ⟨B, clk, hB⟩ := hpack.thenOracle (n := List.length) (z := fun z => [characteristic R' z])
    X (t.comp argLen) (fun _ => by simp)
    (fun z => (hM (pack z)).weaken (by rw [eval_comp]; exact nat_polynomial_eval_monotone t (hpack_len z)))
  refine ⟨R', ⟨_, sat_in_np, B, clk, hB⟩, r, fun w => ?_⟩
  have hzl (u : Transcript (p.eval w.length)) : (frame w (List.ofFn u)).length = zLen.eval w.length := by
    simp [zLen, frame, unary_length]; omega
  have hrLe : p.eval w.length + (q.comp zLen).eval w.length ≤ r.eval w.length := by simp [r]
  have hpack_eq (u : Transcript (p.eval w.length)) (v : Transcript ((q.comp zLen).eval w.length)) :
      pack (frame w (List.ofFn (pairEquiv _ _ (u, v)))) =
        frame (frame w (List.ofFn u)) (List.ofFn v) := by
    have hcat (v : Transcript ((q.comp zLen).eval w.length)) :
        List.ofFn (pairEquiv (p.eval w.length) ((q.comp zLen).eval w.length) (u, v)) = List.ofFn u ++ List.ofFn v := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp only [List.length_ofFn] at hi
        by_cases h1 : i < p.eval w.length
        · rw [List.getElem_ofFn, List.getElem_append_left (by rw [List.length_ofFn]; exact h1), List.getElem_ofFn]
          simp [pairEquiv, h1]
        · rw [List.getElem_ofFn, List.getElem_append_right (by rw [List.length_ofFn]; exact Nat.le_of_not_lt h1), List.getElem_ofFn]
          simp [pairEquiv, h1]
    have harg : CountAccess.argument (frame w (List.ofFn (pairEquiv _ _ (u, v)))) =
        w ++ List.ofFn (pairEquiv _ _ (u, v)) := by
      rw [frame, List.append_assoc, CountAccess.argument_eq]
    have hidx : CountAccess.index (frame w (List.ofFn (pairEquiv _ _ (u, v)))) = w.length := by
      rw [frame, List.append_assoc, CountAccess.index_eq]
    dsimp only [pack]
    have hw0 : UniformTwo.word (frame w (List.ofFn (pairEquiv _ _ (u, v)))) = w := by
      rw [UniformTwo.unframe]
    rw [hw0, harg, hidx, List.drop_left, hcat v,
      List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
      List.take_of_length_le (by simp)]
  have hr_eq : r.eval w.length = p.eval w.length + (q.comp zLen).eval w.length := by simp [r]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := (hq (frame w (List.ofFn u))).mp hu
    let v' : Transcript ((q.comp zLen).eval w.length) := fun i =>
      v ⟨i.val, by rw [hzl u, ← eval_comp]; exact i.isLt⟩
    have hv'_ofFn : List.ofFn v' = List.ofFn v :=
      List.ext_getElem (by simp [hzl u]) fun i hi _ => by simp [v']
    obtain ⟨uv, huv⟩ := prefix_onto hrLe (pairEquiv _ _ (u, v'))
    have huv_eq : List.ofFn uv = List.ofFn (pairEquiv _ _ (u, v')) := by
      apply List.ext_getElem
      · simp [hr_eq]
      · intro i hi _
        have hi' : i < p.eval w.length + (q.comp zLen).eval w.length := by
          rw [List.length_ofFn] at hi; omega
        have hget := congrFun huv ⟨i, hi'⟩
        simpa only [padCoinPrefix, Fin.castLE, List.getElem_ofFn] using hget
    refine ⟨uv, ?_⟩
    simp only [R', huv_eq, hpack_eq, hv'_ofFn]
    exact hv
  · rintro ⟨uv, huv⟩
    let sp := readPair (m := p.eval w.length) (n := (q.comp zLen).eval w.length) (padCoinPrefix hrLe uv)
    have huv_eq : List.ofFn uv = List.ofFn (pairEquiv _ _ sp) := by
      apply List.ext_getElem
      · simp [hr_eq]
      · intro i hi _
        have hi' : i < p.eval w.length + (q.comp zLen).eval w.length := by
          rw [List.length_ofFn] at hi; omega
        simp only [List.getElem_ofFn]
        have hpe := congrFun ((pairEquiv _ _).apply_symm_apply (padCoinPrefix hrLe uv)) ⟨i, hi'⟩
        exact hpe.symm
    refine ⟨sp.1, (hq (frame w (List.ofFn sp.1))).mpr ?_⟩
    let v : Transcript (q.eval (frame w (List.ofFn sp.1)).length) := fun i =>
      sp.2 ⟨i.val, i.isLt.trans_eq (by rw [hzl sp.1, eval_comp])⟩
    have hv_ofFn : List.ofFn v = List.ofFn sp.2 :=
      List.ext_getElem (by simp [hzl sp.1]) fun i hi _ => by simp [v]
    refine ⟨v, ?_⟩
    simp only [R', huv_eq, hpack_eq] at huv
    rwa [hv_ofFn]

private def stripBlocks : Blocks → Nat → Nat → List Bool → List Bool
  | .done, _, _, _ => []
  | .existsBits r tail, n, m, xs | .forallBits r tail, n, m, xs =>
      xs.take (r.eval n) ++ stripBlocks tail n m (xs.drop (r.eval m))

private theorem stripBlocks_writes (B : Blocks) :
    ∀ {A : Type} {s : A → List Bool} {n m : A → Nat} {xs : A → List Bool},
      Counts s n → Counts s m → Writes s xs →
      Writes s (fun a => stripBlocks B (n a) (m a) (xs a)) := by
  induction B with
  | done => intro _ s _ _ _ _ _ _; exact Writes.fixed s []
  | existsBits r tail ih | forallBits r tail ih =>
    intro _ _ _ _ _ hn hm hxs
    exact (hxs.take (hn.eval r)).append (ih hn hm (hxs.drop (hm.eval r)))

private def projAssign : (B : Blocks) → {n m : Nat} → n ≤ m →
    Assignments (B.instantiate m) → Assignments (B.instantiate n)
  | .done, _, _, _, a => a
  | .existsBits r tail, _, _, hnm, a =>
      (padCoinPrefix (nat_polynomial_eval_monotone r hnm) a.1, projAssign tail hnm a.2)
  | .forallBits r tail, _, _, hnm, a =>
      (padCoinPrefix (nat_polynomial_eval_monotone r hnm) a.1, projAssign tail hnm a.2)

private theorem stripBlocks_flat (B : Blocks) {n m : Nat} (hnm : n ≤ m)
    (a : Assignments (B.instantiate m)) :
    stripBlocks B n m (List.ofFn (Word.flat (B.instantiate m) a)) =
      List.ofFn (Word.flat (B.instantiate n) (projAssign B hnm a)) := by
  induction B with
  | done =>
    exact (List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; rfl)).symm
  | existsBits r tail ih =>
    change stripBlocks (.existsBits r tail) n m
      (List.ofFn (Word.flat (.existsBits (r.eval m) (tail.instantiate m)) (a.1, a.2))) =
      List.ofFn (Word.flat (.existsBits (r.eval n) (tail.instantiate n))
        (padCoinPrefix (nat_polynomial_eval_monotone r hnm) a.1, projAssign tail hnm a.2))
    rw [flat_layer, flat_layer, stripBlocks]
    have htake : (List.ofFn a.1 ++ List.ofFn (Word.flat (tail.instantiate m) a.2)).take (r.eval n) =
        List.ofFn (padCoinPrefix (nat_polynomial_eval_monotone r hnm) a.1) := by
      have hle := nat_polynomial_eval_monotone r hnm
      rw [List.take_append_of_le_length (by simpa using hle)]
      apply List.ext_getElem <;> simp [hle, padCoinPrefix]
    rw [htake, List.drop_left' List.length_ofFn, ih a.2]
  | forallBits r tail ih =>
    change stripBlocks (.forallBits r tail) n m
      (List.ofFn (Word.flat (.forallBits (r.eval m) (tail.instantiate m)) (a.1, a.2))) =
      List.ofFn (Word.flat (.forallBits (r.eval n) (tail.instantiate n))
        (padCoinPrefix (nat_polynomial_eval_monotone r hnm) a.1, projAssign tail hnm a.2))
    rw [flat_layer_all, flat_layer_all, stripBlocks]
    have htake : (List.ofFn a.1 ++ List.ofFn (Word.flat (tail.instantiate m) a.2)).take (r.eval n) =
        List.ofFn (padCoinPrefix (nat_polynomial_eval_monotone r hnm) a.1) := by
      have hle := nat_polynomial_eval_monotone r hnm
      rw [List.take_append_of_le_length (by simpa using hle)]
      apply List.ext_getElem <;> simp [hle, padCoinPrefix]
    rw [htake, List.drop_left' List.length_ofFn, ih a.2]

private theorem trueFor_projAssign (B : Blocks) {n m : Nat} (hnm : n ≤ m)
    (f : Assignments (B.instantiate n) → Bool) :
    trueFor (B.instantiate m) (fun a => f (projAssign B hnm a)) = trueFor (B.instantiate n) f := by
  induction B with
  | done => rfl
  | existsBits r tail ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [Blocks.instantiate, trueFor, @decide_eq_true_iff _ (Classical.propDecidable _)]
    change (∃ x : Transcript (r.eval m),
      trueFor (tail.instantiate m) (fun b => f (padCoinPrefix (nat_polynomial_eval_monotone r hnm) x, projAssign tail hnm b)) = true) ↔
      ∃ y : Transcript (r.eval n), trueFor (tail.instantiate n) (fun b => f (y, b)) = true
    exact (exists_congr fun x => Iff.of_eq (congrArg (· = true)
      (ih (fun b => f (padCoinPrefix (nat_polynomial_eval_monotone r hnm) x, b))))).trans
      ((prefix_onto (nat_polynomial_eval_monotone r hnm)).exists
        (p := fun y => trueFor (tail.instantiate n) (fun b => f (y, b)) = true)).symm
  | forallBits r tail ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [Blocks.instantiate, trueFor, @decide_eq_true_iff _ (Classical.propDecidable _)]
    change (∀ x : Transcript (r.eval m),
      trueFor (tail.instantiate m) (fun b => f (padCoinPrefix (nat_polynomial_eval_monotone r hnm) x, projAssign tail hnm b)) = true) ↔
      ∀ y : Transcript (r.eval n), trueFor (tail.instantiate n) (fun b => f (y, b)) = true
    exact (forall_congr' fun x => Iff.of_eq (congrArg (· = true)
      (ih (fun b => f (padCoinPrefix (nat_polynomial_eval_monotone r hnm) x, b))))).trans
      ((prefix_onto (nat_polynomial_eval_monotone r hnm)).forall
        (p := fun y => trueFor (tail.instantiate n) (fun b => f (y, b)) = true)).symm

/-- If `SAT` is low for `Σ₂^p`, the entire polynomial hierarchy collapses to `Σ₂^p = Π₂^p`. -/
theorem low_sat_implies_ph_collapse (hlow : LowForSigmaTwo CircuitSATGeneratorTM.SAT) :
    InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := by
  have hpi_sig : ∀ L, InPiTwo L → InSigmaTwo L := fun L hL =>
    hlow L (sigma_two_oracle_of_pi_two hL)
  have hneg : ∀ L, InSigmaTwo L → InSigmaTwo (fun w => ¬ L w) := fun L hL =>
    hpi_sig (fun w => ¬ L w) (show InSigmaTwo (fun w => ¬ ¬ L w) by simpa only [not_not] using hL)
  have hforall : ∀ K (p : Polynomial Nat), InSigmaTwo K →
      InSigmaTwo (fun w => ∀ u : Transcript (p.eval w.length), K (frame w (List.ofFn u))) := by
    intro K p hK
    have h1 := hneg _ (sigma_two_closed_exists (hneg K hK) p)
    simpa only [not_exists, not_not] using h1
  have hblocks : ∀ (B : Blocks) (G : Generator),
      InSigmaTwo (fun w =>
        trueFor (B.instantiate w.length)
          (fun a => (G.generate (frame w (List.ofFn (Word.flat (B.instantiate w.length) a)))).headD false) = true) := by
    intro B
    induction B with
    | done =>
      intro G
      have hnp : InNP (fun w => ∃ _ : Transcript ((0 : Polynomial Nat).eval w.length),
          (G.generate (frame w [])).headD false = true) := by
        apply UniformTwo.np_of_tests 0 (fun w _ => (G.generate (frame w [])).headD false)
        let Dom := Σ w : List Bool, Transcript ((0 : Polynomial Nat).eval w.length)
        let src (a : Dom) := beforeInput a.1 a.2
        have hw := (read_frame (s := src) (w := fun a => a.1) (r := fun a => List.ofFn a.2)
          (Writes.input src)).1
        exact ((hw.pair (Writes.fixed src [])).map (g := G.generate) ⟨G, rfl⟩).head
      have hsig := sigma_two_of_pnp (UniformTwo.np_pnp hnp)
      refine Eq.mp (congrArg InSigmaTwo (funext fun w => propext ?_)) hsig
      simp only [Blocks.instantiate, trueFor, exists_const]
      let u0 : done.Assignments := ()
      have hnil : [] = List.ofFn (Word.flat done u0) :=
        (List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; rfl)).symm
      exact iff_of_eq (congrArg (fun l => (G.generate (frame w l)).headD false = true) hnil)
    | existsBits p tail ih =>
      intro G
      let lift (raw : List Bool) : List Bool :=
        let z := UniformTwo.word raw
        let v := (CountAccess.argument raw).drop (CountAccess.index raw)
        let w := UniformTwo.word z
        let u := (CountAccess.argument z).drop (CountAccess.index z)
        G.generate (frame w (u ++ stripBlocks tail w.length z.length v))
      obtain ⟨G', hG'⟩ : Writes id lift := by
        obtain ⟨i1, r1⟩ := CountAccess.read (Writes.input (id : List Bool → List Bool))
        have hz : Writes id UniformTwo.word := r1.take i1
        have hv := r1.drop i1
        obtain ⟨i2, r2⟩ := CountAccess.read hz
        have hw : Writes id (fun raw => UniformTwo.word (UniformTwo.word raw)) := r2.take i2
        have hu := r2.drop i2
        have hs := stripBlocks_writes tail hw.length hz.length hv
        exact (hw.pair (hu.append hs)).map (g := G.generate) ⟨G, rfl⟩
      have hG'_eq (w u v : List Bool) :
          G'.generate (frame (frame w u) v) =
            G.generate (frame w (u ++ stripBlocks tail w.length (frame w u).length v)) := by
        have e := hG' (frame (frame w u) v)
        simp only [lift, id_eq, UniformTwo.unframe] at e
        have ha1 : CountAccess.argument (frame (frame w u) v) = frame w u ++ v := by
          rw [frame, List.append_assoc, CountAccess.argument_eq]
        have hi1 : CountAccess.index (frame (frame w u) v) = (frame w u).length := by
          rw [frame, List.append_assoc, CountAccess.index_eq]
        have ha2 : CountAccess.argument (frame w u) = w ++ u := by
          rw [frame, List.append_assoc, CountAccess.argument_eq]
        have hi2 : CountAccess.index (frame w u) = w.length := by
          rw [frame, List.append_assoc, CountAccess.index_eq]
        rwa [ha1, hi1, List.drop_left, ha2, hi2, List.drop_left] at e
      have hK := ih G'
      have hE := sigma_two_closed_exists hK p
      refine Eq.mp (congrArg InSigmaTwo (funext fun w => propext ?_)) hE
      simp only [Blocks.instantiate, trueFor, @decide_eq_true_iff _ (Classical.propDecidable _)]
      refine exists_congr fun u => Iff.of_eq (congrArg (· = true) ?_)
      have hle : w.length ≤ (frame w (List.ofFn u)).length := by simp [frame, unary_length]; omega
      have hfn : (fun a : Assignments (tail.instantiate (frame w (List.ofFn u)).length) =>
          (G'.generate (frame (frame w (List.ofFn u)) (List.ofFn (Word.flat _ a)))).headD false) =
          fun a => (G.generate (frame w (List.ofFn (Word.flat (.existsBits (p.eval w.length) (tail.instantiate w.length))
            (u, projAssign tail hle a))))).headD false := by
        funext a
        rw [hG'_eq, stripBlocks_flat tail hle a, flat_layer]
      rw [hfn]
      exact trueFor_projAssign tail hle (fun ys =>
        (G.generate (frame w (List.ofFn (Word.flat (.existsBits (p.eval w.length) (tail.instantiate w.length)) (u, ys))))).headD false)
    | forallBits p tail ih =>
      intro G
      let lift (raw : List Bool) : List Bool :=
        let z := UniformTwo.word raw
        let v := (CountAccess.argument raw).drop (CountAccess.index raw)
        let w := UniformTwo.word z
        let u := (CountAccess.argument z).drop (CountAccess.index z)
        G.generate (frame w (u ++ stripBlocks tail w.length z.length v))
      obtain ⟨G', hG'⟩ : Writes id lift := by
        obtain ⟨i1, r1⟩ := CountAccess.read (Writes.input (id : List Bool → List Bool))
        have hz : Writes id UniformTwo.word := r1.take i1
        have hv := r1.drop i1
        obtain ⟨i2, r2⟩ := CountAccess.read hz
        have hw : Writes id (fun raw => UniformTwo.word (UniformTwo.word raw)) := r2.take i2
        have hu := r2.drop i2
        have hs := stripBlocks_writes tail hw.length hz.length hv
        exact (hw.pair (hu.append hs)).map (g := G.generate) ⟨G, rfl⟩
      have hG'_eq (w u v : List Bool) :
          G'.generate (frame (frame w u) v) =
            G.generate (frame w (u ++ stripBlocks tail w.length (frame w u).length v)) := by
        have e := hG' (frame (frame w u) v)
        simp only [lift, id_eq, UniformTwo.unframe] at e
        have ha1 : CountAccess.argument (frame (frame w u) v) = frame w u ++ v := by
          rw [frame, List.append_assoc, CountAccess.argument_eq]
        have hi1 : CountAccess.index (frame (frame w u) v) = (frame w u).length := by
          rw [frame, List.append_assoc, CountAccess.index_eq]
        have ha2 : CountAccess.argument (frame w u) = w ++ u := by
          rw [frame, List.append_assoc, CountAccess.argument_eq]
        have hi2 : CountAccess.index (frame w u) = w.length := by
          rw [frame, List.append_assoc, CountAccess.index_eq]
        rwa [ha1, hi1, List.drop_left, ha2, hi2, List.drop_left] at e
      have hK := ih G'
      have hF := hforall _ p hK
      refine Eq.mp (congrArg InSigmaTwo (funext fun w => propext ?_)) hF
      simp only [Blocks.instantiate, trueFor, @decide_eq_true_iff _ (Classical.propDecidable _)]
      refine forall_congr' fun u => Iff.of_eq (congrArg (· = true) ?_)
      have hle : w.length ≤ (frame w (List.ofFn u)).length := by simp [frame, unary_length]; omega
      have hfn : (fun a : Assignments (tail.instantiate (frame w (List.ofFn u)).length) =>
          (G'.generate (frame (frame w (List.ofFn u)) (List.ofFn (Word.flat _ a)))).headD false) =
          fun a => (G.generate (frame w (List.ofFn (Word.flat (.forallBits (p.eval w.length) (tail.instantiate w.length))
            (u, projAssign tail hle a))))).headD false := by
        funext a
        rw [hG'_eq, stripBlocks_flat tail hle a, flat_layer_all]
      rw [hfn]
      exact trueFor_projAssign tail hle (fun ys =>
        (G.generate (frame w (List.ofFn (Word.flat (.forallBits (p.eval w.length) (tail.instantiate w.length)) (u, ys))))).headD false)
  have hph_sig : ∀ L, InPH L → InSigmaTwo L := by
    rintro L ⟨D, hTot, hDef⟩
    let M := verifierMachine D.verifier
    let evalRaw (raw : List Bool) : List Bool :=
      let w := UniformTwo.word raw
      let xs := (CountAccess.argument raw).drop (CountAccess.index raw)
      [report M (replay M (fixedInput w ++ xs) (List.replicate (D.clock.eval w.length) false))]
    obtain ⟨G, hG⟩ : Writes id evalRaw := by
      obtain ⟨hi, hrest⟩ := CountAccess.read (Writes.input (id : List Bool → List Bool))
      have hw : Writes id UniformTwo.word := hrest.take hi
      have hxs := hrest.drop hi
      have hfix := (hw.length.unary.append hw).append hxs
      have hticks : Writes id (fun raw => List.replicate (D.clock.eval (UniformTwo.word raw).length) false) :=
        (Writes.digits (hw.length.eval D.clock) (fun _ _ => false) (Tests.fixed _ false)).eq fun _ => by simp
      exact (Batch.result_writer M hfix hticks true).eq fun _ => rfl
    have hsig := hblocks D.blocks G
    refine Eq.mp (congrArg InSigmaTwo (funext fun w => propext ?_)) hsig
    have hacc : (fun a : Assignments (D.blocks.instantiate w.length) =>
        (G.generate (frame w (List.ofFn (Word.flat _ a)))).headD false) = D.accepts w := by
      funext a
      have e := hG (frame w (List.ofFn (Word.flat _ a)))
      simp only [evalRaw, id_eq, UniformTwo.unframe] at e
      have ha : CountAccess.argument (frame w (List.ofFn (Word.flat _ a))) = w ++ List.ofFn (Word.flat _ a) := by
        rw [frame, List.append_assoc, CountAccess.argument_eq]
      have hi : CountAccess.index (frame w (List.ofFn (Word.flat _ a))) = w.length := by
        rw [frame, List.append_assoc, CountAccess.index_eq]
      rw [ha, hi, List.drop_left] at e
      rw [e, List.headD_cons]
      obtain ⟨b, hb⟩ := hTot w (Word.flat _ a)
      have hvr := verifierMachine_replay D.verifier hb
      refine hvr.trans ?_
      unfold Description.accepts
      apply Bool.eq_iff_iff.mpr
      rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
      constructor
      · rintro rfl; exact hb
      · intro htr
        exact (D.verifier.circuit_eval _ _ _ _ hb).symm.trans (D.verifier.circuit_eval _ _ _ _ htr)
    rw [hacc]
    change trueFor (D.prefixAt w) (D.accepts w) = true ↔ L w
    rw [hDef w]
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  exact ⟨funext fun L => propext ⟨hph_sig L, sigma_two_ph⟩,
    funext fun L => propext ⟨hneg L, hpi_sig L⟩⟩

/-- **Boppana–Håstad–Zachos (BHZ) theorem (unconditional)**:
if `L` is `NP`-hard and `L ∈ coAM`, then `NP ⊆ coAM` and `PH = Σ₂^p = Π₂^p`. -/
theorem bhz_of_np_hard {L : List Bool → Prop} (hHard : NPHard L)
    (hcoAM : InAM (fun w => ¬ L w)) :
    (∀ K : List Bool → Prop, InNP K → InAM (fun w => ¬ K w)) ∧
      InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo := by
  have hnp_coam : ∀ K : List Bool → Prop, InNP K → InAM (fun w => ¬ K w) := by
    intro K hK
    obtain ⟨G, hG⟩ := hHard K hK
    exact am_closed_many_one ⟨G, fun w => not_congr (hG w)⟩ hcoAM
  have hsat := coam_sat_implies_am_inter_coam_sat (hnp_coam _ sat_in_np)
  exact ⟨hnp_coam, low_sat_implies_ph_collapse (am_inter_coam_low_sigma_two hsat)⟩

/-- End-to-end BHZ consequence of Corollary 1 (§B.3.5):
if an `NP`-hard language `L` admits a `LocalCertSystem` with `badProb x ≤ 1/12`
for all sufficiently long inputs `x`, then `NP ⊆ coAM` and `PH = Σ₂^p = Π₂^p`. -/
theorem localCert_np_hard_collapse {L : List Bool → Prop} (S : LocalCertSystem L)
    (hHard : NPHard L)
    (heventual : ∃ cut : Nat, ∀ x : List Bool, cut ≤ x.length → S.badProb x ≤ (1 / 12 : ℝ)) :
    (∀ K : List Bool → Prop, InNP K → InAM (fun w => ¬ K w)) ∧
      InPH = InSigmaTwo ∧ InSigmaTwo = InPiTwo :=
  bhz_of_np_hard hHard (localCert_corollary1_am_coam S heventual).2

end BHZ

section RelativizedLautemann

private def traceAnswersList (M : Machine) (A : List Bool → Bool) (input : List Bool) :
    Nat → List Bool
  | 0 => []
  | T + 1 =>
    let pref := traceAnswersList M A input T
    pref ++ [A (query M (replay M input pref))]

private theorem traceAnswersList_length (M : Machine) (A : List Bool → Bool) (input : List Bool)
    (T : Nat) : (traceAnswersList M A input T).length = T := by
  induction T with
  | zero => rfl
  | succ T ih => simp [traceAnswersList, ih]

private theorem traceAnswersList_take (M : Machine) (A : List Bool → Bool) (input : List Bool) :
    ∀ {T j : Nat}, j ≤ T → (traceAnswersList M A input T).take j = traceAnswersList M A input j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | T + 1, j, h => by
    by_cases hj : j = T + 1
    · subst hj; exact List.take_of_length_le (by rw [traceAnswersList_length])
    · rw [traceAnswersList, List.take_append_of_le_length (by rw [traceAnswersList_length]; omega)]
      exact traceAnswersList_take M A input (by omega)

private theorem traceAnswersList_get (M : Machine) (A : List Bool → Bool) (input : List Bool) :
    ∀ {T j : Nat} (hj : j < T),
      (traceAnswersList M A input T)[j]'(by rw [traceAnswersList_length]; exact hj) =
        A (query M (replay M input (traceAnswersList M A input j)))
  | 0, _, hj => by omega
  | T + 1, j, hj => by
    by_cases h : j < T
    · simp only [traceAnswersList]
      rw [List.getElem_append_left (by rw [traceAnswersList_length]; exact h)]
      exact traceAnswersList_get M A input h
    · have heq : j = T := by omega
      subst heq
      simp only [traceAnswersList]
      rw [List.getElem_append_right (by rw [traceAnswersList_length])]
      simp [traceAnswersList_length]

private theorem replay_agrees_of_consistent {M : Machine} {A : List Bool → Bool}
    {T : Nat} {input : List Bool} {b : Bool} (ran : Returns M A input [b] T)
    (ans : Transcript T)
    (hcons : ∀ j : Fin T,
      let cfg := replay M input ((List.ofFn ans).take j.val)
      (M.queryAt cfg).isSome = true → ans j = A (query M cfg)) :
    report M (replay M input (List.ofFn ans)) = b := by
  obtain ⟨d, r, stop, out⟩ := ran
  obtain ⟨qs, k, hk, tr⟩ := TraceWithin.of_run M.queryAt r
  have haux : ∀ {c e : M.base.Cfg} {n : Nat} {log : List (List Bool)},
      Trace (M.step A) M.queryAt c e n log →
      ∀ {i : Nat}, i + n = k → replay M input ((List.ofFn ans).take i) = c →
      replay M input ((List.ofFn ans).take k) = e := by
    intro c e n log htr
    induction htr with
    | refl => intro i hi hcur; rwa [show i = k by omega] at hcur
    | @next u v _ r rest step _ ih =>
      intro i hi hcur
      have hj : i < T := by omega
      have hstep : advance M u (ans ⟨i, hj⟩) = v := by
        obtain ⟨l, reg, stk⟩ := u
        cases l with
        | none => cases step
        | some l =>
          cases e : M.calls l with
          | false =>
            simp only [Machine.step, e, Bool.false_eq_true, ↓reduceIte] at step
            simp only [advance, instruction, e, Bool.false_eq_true, ↓reduceIte]
            exact Option.some.inj step
          | true =>
            have hq := hcons ⟨i, hj⟩ (hcur.symm ▸ by simp [Machine.queryAt, e])
            rw [hcur] at hq
            simp only [Machine.step, e, ↓reduceIte] at step
            simp only [advance, instruction, e, ↓reduceIte, hq, query]
            exact Option.some.inj step
      exact ih (i := i + 1) (by omega)
        (by rw [take_ofFn_succ ans hj, Batch.replay_snoc, hcur, hstep])
  have h := haux tr (Nat.zero_add k) rfl
  have hhalt : ∀ (c : M.base.Cfg), c.l = none → ∀ xs : List Bool, xs.foldl (advance M) c = c := by
    intro c hc xs; induction xs with | nil => rfl | cons x xs ih => simp [advance, hc, ih]
  have hfull : replay M input (List.ofFn ans) = d := by
    rw [← List.take_append_drop k (List.ofFn ans), BitOracleReplay.replay, List.foldl_append]
    exact (congrArg (fun c => ((List.ofFn ans).drop k).foldl (advance M) c) h).trans (hhalt d stop _)
  rw [hfull, BitOracleReplay.report, out]; rfl

private theorem lautemann_machines (M : Machine) (coins time : Polynomial Nat) :
    let kP : Polynomial Nat := coins + 100
    let twoK : Polynomial Nat := C 2 * kP
    let dP : Polynomial Nat := twoK * coins
    let tP : Polynomial Nat := dP + 1
    let uP : Polynomial Nat := tP * dP
    let qTot : Polynomial Nat := tP * (twoK * time)
    let vP : Polynomial Nat := dP + qTot
    ∃ (G H : Generator),
      ∀ (w : List Bool) (u : Transcript (uP.eval w.length)) (v : Transcript (vP.eval w.length)),
        let n := w.length
        let k := kP.eval n; let tk := twoK.eval n; let d := dP.eval n
        let t := tP.eval n; let T := time.eval n; let qt := qTot.eval n
        let hu : t * d ≤ uP.eval n := by simp [uP, t, d]
        let hv : d + qt ≤ vP.eval n := by simp [vP, d, qt]
        let shifts := padCoinPrefix hu u
        let vsp := readPair (padCoinPrefix hv v)
        let tapeAt (j : Fin t) (l : Fin tk) : Transcript (coins.eval n) :=
          let gj := AdaptiveSATBlocks.readTable (m := tk) (n := coins.eval n)
            (padCoinPrefix (by simp [d, dP, tk] : tk * coins.eval n ≤ d) vsp.1) l
          let sj := AdaptiveSATBlocks.readTable (m := tk) (n := coins.eval n)
            (padCoinPrefix (by simp [d, dP, tk] : tk * coins.eval n ≤ d)
              (AdaptiveSATBlocks.readTable (m := t) (n := d) shifts j)) l
          fun idx => Bool.xor (gj idx) (sj idx)
        let ansAt (j : Fin t) (l : Fin tk) : Transcript T :=
          let a1 := padCoinPrefix (by simp [qt, qTot, t, tk, T] : t * (tk * T) ≤ qt) vsp.2
          AdaptiveSATBlocks.readTable (m := tk) (n := T)
            (AdaptiveSATBlocks.readTable (m := t) (n := tk * T) a1 j) l
        let qFn (idx : Fin (t * (tk * T))) : List Bool :=
          let j := (finProdFinEquiv.symm idx).1
          let ls := finProdFinEquiv.symm (finProdFinEquiv.symm idx).2
          query M (replay M (beforeInput w (tapeAt j ls.1)) ((List.ofFn (ansAt j ls.1)).take ls.2.val))
        G.generate (beforeInput (beforeInput w u) v) = frameWords (List.ofFn qFn) ∧
        ∀ (reps : Transcript (t * (tk * T))),
          H.generate (beforeInput (beforeInput w u) v ++ List.ofFn reps) =
            [(decide (∃ idx : Fin (t * (tk * T)),
                let j := (finProdFinEquiv.symm idx).1
                let ls := finProdFinEquiv.symm (finProdFinEquiv.symm idx).2
                (M.queryAt (replay M (beforeInput w (tapeAt j ls.1))
                  ((List.ofFn (ansAt j ls.1)).take ls.2.val))).isSome = true ∧
                ansAt j ls.1 ls.2 ≠ reps idx)) ||
              decide (∃ j : Fin t, k < ∑ l : Fin tk,
                if report M (replay M (beforeInput w (tapeAt j l)) (List.ofFn (ansAt j l)))
                then 1 else 0)] := by
  intro kP twoK dP tP uP qTot vP
  let Dom := Σ w : List Bool, Transcript (uP.eval w.length) × Transcript (vP.eval w.length)
  let src (a : Dom) := beforeInput (beforeInput a.1 a.2.1) a.2.2
  obtain ⟨hwu, hv⟩ := read_frame (s := src) (w := fun a => beforeInput a.1 a.2.1)
    (r := fun a => List.ofFn a.2.2) (Writes.input src)
  obtain ⟨hw, hu⟩ := read_frame (s := src) (w := fun a => a.1)
    (r := fun a => List.ofFn a.2.1) hwu
  have hn := hw.length
  have hc := hn.eval coins; have hT := hn.eval time
  have hk := hn.eval kP; have htk := hn.eval twoK
  have hd := hn.eval dP; have ht := hn.eval tP; have hqt := hn.eval qTot
  have hsh := prefix_writer (ht.mul hd) (fun a => by simp [uP]) (fun a => a.2.1) hu
  have hv' := prefix_writer (hd.add hqt) (fun a => by simp [vP]) (fun a => a.2.2) hv
  obtain ⟨hg, ha0⟩ := Writes.blocks (n := fun a => qTot.eval a.1.length) hd hv'
  have ha1 := prefix_writer (ht.mul (htk.mul hT)) (fun a => by simp [qTot]) _ ha0
  have hN : Counts src (fun a => tP.eval a.1.length * (twoK.eval a.1.length * time.eval a.1.length)) :=
    ht.mul (htk.mul hT)
  let tapeOf (a : Dom) (j : Fin (tP.eval a.1.length)) (l : Fin (twoK.eval a.1.length)) :
      Transcript (coins.eval a.1.length) :=
    let gj := AdaptiveSATBlocks.readTable
      (padCoinPrefix (by simp [dP] : twoK.eval a.1.length * coins.eval a.1.length ≤ dP.eval a.1.length)
        (readPair (m := dP.eval a.1.length) (n := qTot.eval a.1.length)
          (padCoinPrefix (by simp [vP] : dP.eval a.1.length + qTot.eval a.1.length ≤ vP.eval a.1.length) a.2.2)).1) l
    let sj := AdaptiveSATBlocks.readTable
      (padCoinPrefix (by simp [dP] : twoK.eval a.1.length * coins.eval a.1.length ≤ dP.eval a.1.length)
        (AdaptiveSATBlocks.readTable
          (padCoinPrefix (by simp [uP] : tP.eval a.1.length * dP.eval a.1.length ≤ uP.eval a.1.length) a.2.1) j)) l
    fun idx => Bool.xor (gj idx) (sj idx)
  let ansOf (a : Dom) (j : Fin (tP.eval a.1.length)) (l : Fin (twoK.eval a.1.length)) :
      Transcript (time.eval a.1.length) :=
    AdaptiveSATBlocks.readTable
      (AdaptiveSATBlocks.readTable
        (padCoinPrefix (by simp [qTot] : tP.eval a.1.length * (twoK.eval a.1.length * time.eval a.1.length) ≤ qTot.eval a.1.length)
          (readPair (m := dP.eval a.1.length) (n := qTot.eval a.1.length)
            (padCoinPrefix (by simp [vP] : dP.eval a.1.length + qTot.eval a.1.length ≤ vP.eval a.1.length) a.2.2)).2) j) l
  have htape_w : ∀ {Y : Type} {sy : Y → List Bool} (u : Y → Dom)
      (j : ∀ y, Fin (tP.eval (u y).1.length)) (l : ∀ y, Fin (twoK.eval (u y).1.length)),
      Writes sy (fun y => src (u y)) → Counts sy (fun y => (j y).val) → Counts sy (fun y => (l y).val) →
      Writes sy (fun y => List.ofFn (tapeOf (u y) (j y) (l y))) := by
    intro Y sy u j l hsu hj hl
    have hcy := hc.pull u hsu; have htky := htk.pull u hsu; have hdy := hd.pull u hsu
    have hgy := prefix_writer (htky.mul hcy) (fun y => by simp [dP]) _ (hg.pull u hsu)
    have hshy := hsh.pull u hsu
    have hsj0 := Writes.subrow (m := fun y => tP.eval (u y).1.length) hdy hshy j hj
    have hsj := prefix_writer (htky.mul hcy) (fun y => by simp [dP]) _ hsj0
    have hgl := Writes.subrow (m := fun y => twoK.eval (u y).1.length) hcy hgy l hl
    have hsl := Writes.subrow (m := fun y => twoK.eval (u y).1.length) hcy hsj l hl
    let CC (y : Y) := coins.eval (u y).1.length
    exact Writes.digits hcy _ ((Tests.digit (hgl.row CC) (fun r => r.2) (Counts.column sy CC)).xor
      (Tests.digit (hsl.row CC) (fun r => r.2) (Counts.column sy CC)))
  have hans_w : ∀ {Y : Type} {sy : Y → List Bool} (u : Y → Dom)
      (j : ∀ y, Fin (tP.eval (u y).1.length)) (l : ∀ y, Fin (twoK.eval (u y).1.length)),
      Writes sy (fun y => src (u y)) → Counts sy (fun y => (j y).val) → Counts sy (fun y => (l y).val) →
      Writes sy (fun y => List.ofFn (ansOf (u y) (j y) (l y))) := by
    intro Y sy u j l hsu hj hl
    have hTy := hT.pull u hsu; have htky := htk.pull u hsu
    have haj := Writes.subrow (m := fun y => tP.eval (u y).1.length) (htky.mul hTy) (ha1.pull u hsu) j hj
    exact Writes.subrow (m := fun y => twoK.eval (u y).1.length) hTy haj l hl
  let NN (a : Dom) := tP.eval a.1.length * (twoK.eval a.1.length * time.eval a.1.length)
  have hcolN := Counts.column src NN
  have hjN := Counts.prodLeft (m := fun r : Rows NN => tP.eval r.1.1.length)
    (n := fun r : Rows NN => twoK.eval r.1.1.length * time.eval r.1.1.length)
    (i := fun r => r.2) hcolN ((htk.row NN).mul (hT.row NN))
  have hlsN := Counts.prodRight (m := fun r : Rows NN => tP.eval r.1.1.length)
    (n := fun r : Rows NN => twoK.eval r.1.1.length * time.eval r.1.1.length)
    (i := fun r => r.2) hcolN ((htk.row NN).mul (hT.row NN))
  have hlN := Counts.prodLeft (m := fun r : Rows NN => twoK.eval r.1.1.length)
    (n := fun r : Rows NN => time.eval r.1.1.length)
    (i := fun r => (finProdFinEquiv.symm r.2).2) hlsN (hT.row NN)
  have hsN := Counts.prodRight (m := fun r : Rows NN => twoK.eval r.1.1.length)
    (n := fun r : Rows NN => time.eval r.1.1.length)
    (i := fun r => (finProdFinEquiv.symm r.2).2) hlsN (hT.row NN)
  have hinpN := (hw.row NN).pair (htape_w Sigma.fst _ _ ((Writes.input src).row NN) hjN hlN)
  have hprefN := (hans_w Sigma.fst _ _ ((Writes.input src).row NN) hjN hlN).take hsN
  have hqW : Writes (rowInput src NN) (fun r =>
      query M (replay M (beforeInput r.1.1 (tapeOf r.1 (finProdFinEquiv.symm r.2).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm r.2).2).1))
        ((List.ofFn (ansOf r.1 (finProdFinEquiv.symm r.2).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm r.2).2).1)).take
          (finProdFinEquiv.symm (finProdFinEquiv.symm r.2).2).2.val))) :=
    (Batch.result_writer M hinpN hprefN false).eq fun _ => rfl
  obtain ⟨G, hG⟩ := writes_frameWords (k := NN) hN (fun a idx =>
      query M (replay M (beforeInput a.1 (tapeOf a (finProdFinEquiv.symm idx).1
        (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1))
        ((List.ofFn (ansOf a (finProdFinEquiv.symm idx).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1)).take
          (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).2.val))) hqW
  let Post := Σ a : Dom, Transcript (NN a)
  let psrc (z : Post) := src z.1 ++ List.ofFn z.2
  have hbase : Writes psrc (fun z => src z.1) := by
    obtain ⟨hwu0, hr0⟩ := read_frame (s := psrc) (w := fun z => beforeInput z.1.1 z.1.2.1)
      (r := fun z => List.ofFn z.1.2.2 ++ List.ofFn z.2)
      ((Writes.input psrc).eq fun z => by simp [psrc, src, beforeInput, frame, List.append_assoc])
    obtain ⟨hw0, _⟩ := read_frame (s := psrc) (w := fun z => z.1.1)
      (r := fun z => List.ofFn z.1.2.1) hwu0
    exact hwu0.pair ((hr0.take (hw0.length.eval vP)).eq fun z => List.take_left' List.length_ofFn)
  have hreps : Writes psrc (fun z => List.ofFn z.2) :=
    ((Writes.input psrc).drop hbase.length).eq fun _ => List.drop_left
  let Np (z : Post) := NN z.1
  have hbad : Tests psrc (fun z => decide (∃ idx : Fin (Np z),
      let j := (finProdFinEquiv.symm idx).1
      let ls := finProdFinEquiv.symm (finProdFinEquiv.symm idx).2
      (M.queryAt (replay M (beforeInput z.1.1 (tapeOf z.1 j ls.1))
        ((List.ofFn (ansOf z.1 j ls.1)).take ls.2.val))).isSome = true ∧
      ansOf z.1 j ls.1 ls.2 ≠ z.2 idx)) := by
    refine (Tests.some (hN.pull Sigma.fst hbase) (fun (z : Post) (idx : Fin (Np z)) =>
        let j := (finProdFinEquiv.symm idx).1
        let ls := finProdFinEquiv.symm (finProdFinEquiv.symm idx).2
        (M.queryAt (replay M (beforeInput z.1.1 (tapeOf z.1 j ls.1))
          ((List.ofFn (ansOf z.1 j ls.1)).take ls.2.val))).isSome &&
        !(ansOf z.1 j ls.1 ls.2 == z.2 idx)) ?_).same fun z => by
      apply decide_eq_decide.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      rfl
    have hcol := Counts.column psrc Np
    have hs1 : Writes (rowInput psrc Np) (fun r => src r.1.1) := hbase.row Np
    have hsr : Writes (rowInput psrc Np) (fun r => rowInput src NN ⟨r.1.1, r.2⟩) := hcol.unary.append hs1
    have hfl := (Batch.history_flag M hinpN hprefN).pull (fun r : Rows Np => (⟨r.1.1, r.2⟩ : Rows NN)) hsr
    have hbitA := Tests.digit ((hans_w Sigma.fst _ _ ((Writes.input src).row NN) hjN hlN).pull
      (fun r : Rows Np => (⟨r.1.1, r.2⟩ : Rows NN)) hsr)
      (fun r => (finProdFinEquiv.symm (finProdFinEquiv.symm r.2).2).2)
      (hsN.pull (fun r : Rows Np => (⟨r.1.1, r.2⟩ : Rows NN)) hsr)
    have hbitR := Tests.digit (hreps.row Np) (fun r => r.2) hcol
    exact Tests.and hfl (hbitA.beq hbitR).not
  have hcov : Tests psrc (fun z => decide (∃ j : Fin (tP.eval z.1.1.length),
      kP.eval z.1.1.length < ∑ l : Fin (twoK.eval z.1.1.length),
        if report M (replay M (beforeInput z.1.1 (tapeOf z.1 j l)) (List.ofFn (ansOf z.1 j l)))
        then 1 else 0)) := by
    let Tp (z : Post) := tP.eval z.1.1.length
    refine (Tests.some (ht.pull Sigma.fst hbase) (fun (z : Post) (j : Fin (Tp z)) =>
        decide (kP.eval z.1.1.length < ∑ l : Fin (twoK.eval z.1.1.length),
          if report M (replay M (beforeInput z.1.1 (tapeOf z.1 j l)) (List.ofFn (ansOf z.1 j l)))
          then 1 else 0)) ?_).same fun _ => by
      apply decide_eq_decide.mpr
      simp only [decide_eq_true_eq]
    let Tkp (r : Rows Tp) := twoK.eval r.1.1.1.length
    have hsum := ((htk.pull Sigma.fst hbase).row Tp).filter (fun (r : Rows Tp) (l : Fin (Tkp r)) =>
        report M (replay M (beforeInput r.1.1.1 (tapeOf r.1.1 r.2 l)) (List.ofFn (ansOf r.1.1 r.2 l)))) (by
      have hs2 := (hbase.row Tp).row Tkp
      have hj2 := (Counts.column psrc Tp).row Tkp
      have hl2 := Counts.column (rowInput psrc Tp) Tkp
      have hin := (hw.pull (fun q : Rows Tkp => q.1.1.1) hs2).pair
        (htape_w (fun q : Rows Tkp => q.1.1.1) _ _ hs2 hj2 hl2)
      have han := hans_w (fun q : Rows Tkp => q.1.1.1) _ _ hs2 hj2 hl2
      exact (Batch.result_writer M hin han true).eq fun _ => rfl)
    exact ((hk.pull Sigma.fst hbase).row Tp).lt hsum
  obtain ⟨H, hH⟩ := hbad.or hcov
  exact ⟨G, H, fun w u v => ⟨hG ⟨w, u, v⟩, fun reps => hH ⟨⟨w, u, v⟩, reps⟩⟩⟩

/-- Relativized Sipser–Gács–Lautemann theorem: `BPP^O ⊆ Σ₂^{p, O} ∩ Π₂^{p, O}` for every
oracle `O` (proved by non-adaptive trace-consistency checking inside `Σ₂^{p, O}`). -/
theorem bpp_oracle_subset_sigma_two_oracle {O L : List Bool → Prop} (h : InBPPOracle O L) :
    InSigmaTwoOracle O L ∧ InSigmaTwoOracle O (fun w => ¬ L w) := by
  have hone : ∀ {K : List Bool → Prop}, InBPPOracle O K → InSigmaTwoOracle O K := by
    intro K ⟨M, coins, time, hM⟩
    let kP : Polynomial Nat := coins + 100
    let twoK : Polynomial Nat := C 2 * kP
    let dP : Polynomial Nat := twoK * coins
    let tP : Polynomial Nat := dP + 1
    let uP : Polynomial Nat := tP * dP
    let qTot : Polynomial Nat := tP * (twoK * time)
    let vP : Polynomial Nat := dP + qTot
    obtain ⟨G, H, hGH⟩ := lautemann_machines M coins time
    obtain ⟨B, rawTime, hB⟩ := nonadaptive_machine G H
    let inLen : Polynomial Nat := 2 * (2 * X + 1 + uP) + 1 + vP
    refine ⟨B, uP, vP, rawTime.comp inLen, fun w => ?_⟩
    obtain ⟨out, hrun, herr⟩ := hM w
    let n := w.length
    let c := coins.eval n; let k := kP.eval n; let tk := twoK.eval n
    let d := dP.eval n; let t := tP.eval n; let T := time.eval n; let qt := qTot.eval n
    have hlen (u : Transcript (uP.eval n)) (v : Transcript (vP.eval n)) :
        (beforeInput (beforeInput w u) v).length = inLen.eval n := by
      simp [inLen, beforeInput, frame, unary_length, n]; omega
    have hB' (u : Transcript (uP.eval n)) (v : Transcript (vP.eval n)) :
        Returns B (characteristic O) (beforeInput (beforeInput w u) v)
          (H.generate (beforeInput (beforeInput w u) v ++
            (List.ofFn fun idx : Fin (t * (tk * T)) =>
              let j := (finProdFinEquiv.symm idx).1
              let ls := finProdFinEquiv.symm (finProdFinEquiv.symm idx).2
              let shifts := padCoinPrefix (by dsimp only [t, d, uP]; simp : t * d ≤ uP.eval n) u
              let vsp := readPair (m := d) (n := qt) (padCoinPrefix (by dsimp only [d, qt, vP]; simp : d + qt ≤ vP.eval n) v)
              let gj := AdaptiveSATBlocks.readTable (padCoinPrefix (by dsimp only [d, dP, tk, c]; simp : tk * c ≤ d) vsp.1) ls.1
              let sj := AdaptiveSATBlocks.readTable (padCoinPrefix (by dsimp only [d, dP, tk, c]; simp : tk * c ≤ d)
                (AdaptiveSATBlocks.readTable shifts j)) ls.1
              let ans := AdaptiveSATBlocks.readTable
                (AdaptiveSATBlocks.readTable (padCoinPrefix (by dsimp only [qt, qTot, t, tk, T]; simp : t * (tk * T) ≤ qt) vsp.2) j) ls.1
              query M (replay M (beforeInput w fun idx' => Bool.xor (gj idx') (sj idx'))
                ((List.ofFn ans).take ls.2.val))).map (characteristic O)))
          ((rawTime.comp inLen).eval n) := by
      rw [eval_comp, ← hlen u v]
      exact returns_of_traced (hB (characteristic O) _ _ (hGH w u v).1)
    have htot : ∀ (u : Transcript (uP.eval n)) (v : Transcript (vP.eval n)),
        ∃ b : Bool, Returns B (characteristic O) (beforeInput (beforeInput w u) v)
        [b] ((rawTime.comp inLen).eval n) := by
      intro u v
      have hr := hB' u v
      rw [List.map_ofFn] at hr
      rw [(hGH w u v).2] at hr
      exact ⟨_, hr⟩
    refine ⟨htot, ?_⟩
    -- Apply `OracleAmplification.majority_shift_cover_at` to `G_grp := Tape c`.
    let eTape : Tape c ≃ Transcript c :=
      Equiv.arrowCongr (Equiv.refl _) (coinCode.symm.trans finTwoEquiv)
    let eH : (Fin (2 * k) → Tape c) ≃ Transcript (2 * k * c) :=
      (Equiv.piCongrRight fun _ => eTape).trans (tableEquiv (2 * k) c)
    have hxor (g s : Fin (2 * k) → Tape c) (l : Fin (2 * k)) (idx : Fin c) :
        Bool.xor (AdaptiveSATBlocks.readTable (eH g) l idx) (AdaptiveSATBlocks.readTable (eH s) l idx) =
          eTape ((g * s) l) idx := by
      simp only [eH, Equiv.trans_apply, readTable_tableEquiv, Equiv.piCongrRight_apply]
      change (finTwoEquiv (coinCode.symm (g l idx)) ^^ finTwoEquiv (coinCode.symm (s l idx))) =
        finTwoEquiv (coinCode.symm (g l idx * s l idx))
      exact (AdaptiveTapeXorTM.encode_product _ _).symm
    let f : Tape c → Bool := fun x => out (eTape x)
    have herr' : 3 * eventCount (Tape c) (fun x => f x ≠ characteristic K w) ≤ Fintype.card (Tape c) := by
      rw [← Fintype.card_congr eTape] at herr
      have : eventCount (Tape c) (fun x => f x ≠ characteristic K w) =
          eventCount (Transcript c) (fun x => out x ≠ characteristic K w) :=
        eventCount_equiv eTape (fun x => out x ≠ characteristic K w)
      rwa [← this] at herr
    have hcov := majority_shift_cover_at (G := Tape c) c k
      (by rw [Fintype.card_congr eTape]; simp [Transcript])
      (by simp [k, kP]) (by simp [k, kP, c]) f (characteristic K w) herr'
    have hKw : K w ↔ characteristic K w = true := (@decide_eq_true_iff _ (Classical.propDecidable _)).symm
    have htk_eq : tk = 2 * k := by simp [tk, twoK, k]
    have hd_eq : d = 2 * k * c := by simp [d, dP, twoK, k, c]
    have ht_eq : t = 2 * k * c + 1 := by simp [t, tP, dP, twoK, k, c]
    have htk_c : tk * c ≤ d := by dsimp only [tk, c, d, dP]; simp
    have htd : t * d ≤ uP.eval n := by dsimp only [t, d, uP]; simp
    have hdqt : d + qt ≤ vP.eval n := by dsimp only [d, qt, vP]; simp
    have hqtt : t * (tk * T) ≤ qt := by dsimp only [t, tk, T, qt, qTot]; simp
    rw [hKw, ← hcov]
    let eTk : Fin (2 * k) ≃ Fin tk := Equiv.cast (congrArg Fin htk_eq.symm)
    let eD : Transcript (2 * k * c) ≃ Transcript d := Equiv.cast (congrArg Transcript hd_eq.symm)
    let eT : Fin (2 * k * c + 1) ≃ Fin t := Equiv.cast (congrArg Fin ht_eq.symm)
    have hmem_iff (g s : Fin (2 * k) → Tape c) :
        g * s ∈ majorityAccept f k ↔
          k < ∑ l : Fin tk,
            if out (fun idx => Bool.xor
              (AdaptiveSATBlocks.readTable (padCoinPrefix htk_c (eD (eH g))) l idx)
              (AdaptiveSATBlocks.readTable (padCoinPrefix htk_c (eD (eH s))) l idx))
            then 1 else 0 := by
      simp only [majorityAccept, Finset.mem_filter, Finset.mem_univ, true_and, repetitionErrors]
      rw [← Equiv.sum_comp eTk]
      refine iff_of_eq (congrArg (k < ·) (Finset.sum_congr rfl fun l _ => ?_))
      have harg : (fun idx => Bool.xor
          (AdaptiveSATBlocks.readTable (padCoinPrefix htk_c (eD (eH g))) (eTk l) idx)
          (AdaptiveSATBlocks.readTable (padCoinPrefix htk_c (eD (eH s))) (eTk l) idx)) =
          eTape ((g * s) l) := by
        funext idx; rw [← hxor]
        have hr (a : Transcript (2 * k * c)) :
            AdaptiveSATBlocks.readTable (padCoinPrefix htk_c (eD a)) (eTk l) idx =
              AdaptiveSATBlocks.readTable a l idx := by
          dsimp only [eTk, eD]
          revert htk_c
          generalize h1 : tk = tk' at htk_eq ⊢
          generalize h2 : d = d' at hd_eq ⊢
          subst htk_eq hd_eq
          intro _
          rfl
        rw [hr, hr]
      rw [harg]
      change indicator (out (eTape ((g * s) l)) = true) 1 = _
      cases out (eTape ((g * s) l)) <;> simp [indicator]
    constructor
    · rintro ⟨shifts, hsh⟩
      obtain ⟨u, hu⟩ := prefix_onto htd
        (tableEquiv t d fun j => eD (eH (shifts (eT.symm j))))
      refine ⟨u, fun v => ?_⟩
      have hr := hB' u v
      rw [List.map_ofFn, (hGH w u v).2] at hr
      refine Eq.mp (congrArg (fun b => Returns B (characteristic O) (beforeInput (beforeInput w u) v) [b]
        ((rawTime.comp inLen).eval n)) ?_) hr
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      refine or_iff_not_imp_left.mpr fun hbad => ?_
      push Not at hbad
      let vsp := readPair (m := d) (n := qt) (padCoinPrefix hdqt v)
      obtain ⟨j0, hj0⟩ := hsh (eH.symm (eD.symm vsp.1))
      refine ⟨eT j0, ?_⟩
      have hcov' := (hmem_iff (eH.symm (eD.symm vsp.1)) (shifts j0)).mp hj0
      refine hcov'.trans_eq (Finset.sum_congr rfl fun l _ => ?_)
      have ht_eq' : (fun idx => Bool.xor
          (AdaptiveSATBlocks.readTable (padCoinPrefix htk_c (eD (eH (eH.symm (eD.symm vsp.1))))) l idx)
          (AdaptiveSATBlocks.readTable (padCoinPrefix htk_c (eD (eH (shifts j0)))) l idx)) =
          fun idx => Bool.xor
            (AdaptiveSATBlocks.readTable (padCoinPrefix htk_c vsp.1) l idx)
            (AdaptiveSATBlocks.readTable (padCoinPrefix htk_c
              (AdaptiveSATBlocks.readTable (padCoinPrefix htd u) (eT j0))) l idx) := by
        simp [hu, readTable_tableEquiv]
      rw [ht_eq']
      have hrep := replay_agrees_of_consistent (hrun _) _ fun s => by
        intro _ hq
        let idx := finProdFinEquiv (eT j0, finProdFinEquiv (l, s))
        have hbi := hbad idx
        simp only [idx, Equiv.symm_apply_apply, Function.comp_apply, not_and, not_not] at hbi
        exact hbi (by simpa [vsp] using hq)
      rw [hrep]
    · rintro ⟨u, hu⟩
      let shifts (j0 : Fin (2 * k * c + 1)) : Fin (2 * k) → Tape c :=
        eH.symm (eD.symm (AdaptiveSATBlocks.readTable (padCoinPrefix htd u) (eT j0)))
      refine ⟨shifts, fun g => ?_⟩
      let tapeAt (j : Fin t) (l : Fin tk) : Transcript c :=
        fun idx => Bool.xor
          (AdaptiveSATBlocks.readTable (padCoinPrefix htk_c (eD (eH g))) l idx)
          (AdaptiveSATBlocks.readTable (padCoinPrefix htk_c
            (AdaptiveSATBlocks.readTable (padCoinPrefix htd u) j)) l idx)
      let ansAt (j : Fin t) (l : Fin tk) : Transcript T :=
        fun s => (traceAnswersList M (characteristic O) (beforeInput w (tapeAt j l)) T)[s.val]'(by
          rw [traceAnswersList_length]; exact s.isLt)
      let a1 := tableEquiv t (tk * T) fun j => tableEquiv tk T (ansAt j)
      obtain ⟨a2, ha2⟩ := prefix_onto hqtt a1
      obtain ⟨v, hv⟩ := prefix_onto hdqt (pairEquiv d qt (eD (eH g), a2))
      have hr := hB' u v
      rw [List.map_ofFn, (hGH w u v).2] at hr
      have hEq := (List.cons.inj (returns_unique (hu v) hr)).1.symm
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hEq
      have hofFn (j : Fin t) (l : Fin tk) :
          List.ofFn (ansAt j l) = traceAnswersList M (characteristic O) (beforeInput w (tapeAt j l)) T :=
        List.ext_getElem (by simp [traceAnswersList_length]) fun i hi _ => by simp [ansAt]
      have hcons (j : Fin t) (l : Fin tk) (s : Fin T) :
          ansAt j l s = characteristic O (query M (replay M (beforeInput w (tapeAt j l))
            ((List.ofFn (ansAt j l)).take s.val))) := by
        rw [hofFn, traceAnswersList_take _ _ _ s.isLt.le]
        exact traceAnswersList_get _ _ _ s.isLt
      have hno_bad : ∀ idx : Fin (t * (tk * T)),
          ansAt (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1
            (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).2 =
          characteristic O (query M (replay M (beforeInput w (tapeAt (finProdFinEquiv.symm idx).1
            (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1))
            ((List.ofFn (ansAt (finProdFinEquiv.symm idx).1
              (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).1)).take
              (finProdFinEquiv.symm (finProdFinEquiv.symm idx).2).2.val))) := fun idx => hcons _ _ _
      have hrp1 : (readPair (m := dP.eval w.length) (n := qTot.eval w.length)
          (pairEquiv d qt (eD (eH g), a2))).1 = eD (eH g) :=
        congrArg Prod.fst (readPair_pairEquiv (eD (eH g)) a2)
      have hrp2 : (readPair (m := dP.eval w.length) (n := qTot.eval w.length)
          (pairEquiv d qt (eD (eH g), a2))).2 = a2 :=
        congrArg Prod.snd (readPair_pairEquiv (eD (eH g)) a2)
      have hrt1 : ∀ j, AdaptiveSATBlocks.readTable (m := tP.eval w.length)
          (n := twoK.eval w.length * time.eval w.length) a1 j = tableEquiv tk T (ansAt j) :=
        fun j => readTable_tableEquiv _ j
      have hrt2 : ∀ j l, AdaptiveSATBlocks.readTable (m := twoK.eval w.length)
          (n := time.eval w.length) (tableEquiv tk T (ansAt j)) l = ansAt j l :=
        fun j l => readTable_tableEquiv _ l
      simp only [hv, hrp1, hrp2, ha2, hrt1, hrt2, Function.comp_apply] at hEq
      rcases hEq with ⟨idx, _, hne⟩ | ⟨j, hj⟩
      · exact (hne (hno_bad idx)).elim
      · refine ⟨eT.symm j, (hmem_iff g (shifts (eT.symm j))).mpr ?_⟩
        refine hj.trans_eq (Finset.sum_congr rfl fun l _ => ?_)
        have hrep := replay_agrees_of_consistent (hrun (tapeAt j l)) (ansAt j l) (fun s _ => hcons j l s)
        rw [hrep]
        refine if_congr (iff_of_eq (congrArg (· = true) (congrArg out (funext fun idx => ?_)))) rfl rfl
        simp only [shifts, tapeAt, Equiv.apply_symm_apply]
  refine ⟨hone h, hone ?_⟩
  have hneg := relativized_bpp_combine h (Tests.fixed id false) (fun _ b => !b)
  refine Eq.mp (congrArg (InBPPOracle O) (funext fun w => propext ?_)) hneg
  simp [characteristic]

end RelativizedLautemann

end NPOracle.LocalCert
