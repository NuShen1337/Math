import Theoretical.Hierarchy.H2.H2PanelTrainer
import Theoretical.Hierarchy.H2.H2WholeRow
import Theoretical.Hierarchy.H2.H2PinnedCoverage

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel.Trainer

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks BinarySumCheckField

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound slots width adviceTapeCount

noncomputable section

variable {A : PolynomialSATBatchDecision} {n b : Nat}

open Family H2Closure.FirstAssignment

private theorem pair_bits {m d : Nat} (a : Transcript m) (v : Transcript d) :
    List.ofFn (pairEquiv m d (a, v)) = List.ofFn a ++ List.ofFn v := by
  apply List.ext_getElem
  · simp
  intro i hi _
  by_cases e : i < m
  · rw [List.getElem_append_left (by simpa using e)]
    simp [pairEquiv, e]
  · rw [List.getElem_append_right (by simpa using (Nat.le_of_not_lt e))]
    simp [pairEquiv, e]

def encode (u : Sample A n) : Transcript (Family.sampleWidth A n) :=
  pairEquiv _ _ (tableEquiv n (arity n) (fun i => vectorCode _ (u.1 i)),
    tableEquiv (copies n) (seeds A n) u.2)

def repeated (u : Sample A n) : Transcript (rowBits A n) :=
  pairEquiv (trials A n * Family.sampleWidth A n) (trials A n * positions A n)
    (tableEquiv _ _ fun _ => encode u, fun _ => true)

theorem repeated_at (u : Sample A n) (i : Fin (trials A n)) :
    (Decode.row A n (repeated u)).1 i = u := by
  unfold repeated Decode.row Decode.pair Decode.rows
  unfold Family.sampleWidth encode
  simp only [readPair_pairEquiv, readTable_tableEquiv, Decode.bits, id_eq,
    Equiv.symm_apply_apply]

variable {Z : Type} {s : Z → List Bool} {N : Z → Nat}

theorem repeated_timed (hn : Counts s N) (u : ∀ z, Sample A (N z))
    (hu : Writes s (fun z => Family.tape A (u z))) :
    Writes s (fun z => List.ofFn (repeated (u z))) := by
  have he : Writes s (fun z => List.ofFn (encode (u z))) := by
    refine hu.eq fun z => ?_
    exact (pair_bits (tableEquiv (N z) _ (fun i => vectorCode _ ((u z).1 i)))
      (tableEquiv _ _ (u z).2)).symm
  let T (z) := trials A (N z)
  have count := copies_writer A hn
  have rows := flat_timed count (sampleWidth_writer A hn) (fun z _ => encode (u z)) (he.row T)
  have tail : Writes s (fun z => List.replicate (T z * positions A (N z)) true) :=
    count.mul (positions_writer A hn)
  refine (rows.append tail).eq fun z => ?_
  have h := pair_bits (tableEquiv (T z) _ fun _ => encode (u z))
    (fun _ : Fin (T z * positions A (N z)) => true)
  rw [List.ofFn_const] at h
  exact h.symm

variable (G : Family A)

def predictions (a : G.Key n) (v : Sample A n) :=
  learn (fun _ => false) v (fun k => G.propose (fun _ => false) v k a)

theorem predictions_timed (hn : Counts s N)
    (a : ∀ z, G.Key (N z)) (ha : Writes s (fun z => List.ofFn (a z)))
    (v : ∀ z, Sample A (N z)) (hv : Writes s (fun z => Family.tape A (v z))) :
    Writes s (fun z => List.ofFn (predictions G (a z) (v z))) := by
  let K := fun z => positions A (N z)
  let x := fun z (_ : Fin (N z)) => false
  have hx : Writes s (fun z => List.ofFn (x z)) :=
    Writes.digits hn x (Tests.fixed _ false)
  let i := fun z => (⟨0, (positions_trials_pos A (N z)).2⟩ : Fin (trials A (N z)))
  have hi : Counts s (fun z => (i z).val) := Counts.constant _ 0
  have hr := repeated_timed hn v hv
  have col := Counts.column s K
  have q := occurrence_writer A (hn.row K) (fun z => x z.1) (hx.row K)
    (fun z => repeated (v z.1)) (hr.row K) (fun z => i z.1) (hi.row K) (fun z => z.2) col
  have t := Family.tape_writer A (hn.row K) (fun z => x z.1) (hx.row K)
    (fun z => repeated (v z.1)) (hr.row K) (fun z => i z.1) (hi.row K) (fun z => z.2) col
  have pred := G.timed (hn.row K) (fun z => x z.1) (hx.row K) (fun z => repeated (v z.1))
    (hr.row K) (fun z => i z.1) (hi.row K) (fun z => z.2) col (fun z => a z.1) (ha.row K)
  have pref := preference_writer A (hn.row K) (fun z => z.2) col _ q _ t
  have w := width_writer A (limit_writer hn)
  have bit := offset_timed (w.row K) _ _ pred pref
  unfold predictions learn
  apply flat_timed (positions_writer A hn) w
  refine bit.eq fun z => ?_
  simp only [repeated_at, propose, x]

private structure Data (A : PolynomialSATBatchDecision) (P : Polynomial Nat) where
  len : Nat
  a : Params P len
  tape : Sample A len

private def src {P : Polynomial Nat} (d : Data A P) :=
  frame (List.replicate d.len true) (frame (List.ofFn d.a) (Family.tape A d.tape))

private theorem decode {m : Nat} (f : Transcript m) (l : List Bool) (e : l = List.ofFn f) :
    (fun j : Fin m => l[j.val]?.getD false) = f := by
  subst l
  funext j
  simp

theorem compile :
    ∃ (P : Polynomial Nat) (M : Generator), ∀ n, ∀ a : G.Key n, ∃ p : Params P n,
      ∀ v : Sample A n, train A P M p v = predictions G a v := by
  obtain ⟨P, cap⟩ := unary_bound (f := G.bits)
    (G.length (Writes.input (id : List Bool → List Bool)).length)
  have hs := Writes.input (@src A P)
  obtain ⟨hl, rest⟩ := read_frame (w := fun d : Data A P => List.replicate d.len true)
    (r := fun d => frame (List.ofFn d.a) (Family.tape A d.tape)) hs
  obtain ⟨ha, ht⟩ := read_frame (s := @src A P) (w := fun d => List.ofFn d.a)
    (r := fun d => Family.tape A d.tape) rest
  have hn : Counts (@src A P) Data.len := hl
  have raw := prefix_writer (G.length hn) (fun d => cap d.len) (fun d => d.a) ha
  obtain ⟨M, hM⟩ := predictions_timed G hn _ raw (fun d => d.tape) ht
  refine ⟨P, M, fun n a => ?_⟩
  obtain ⟨p, hp⟩ := prefix_onto (cap n) a
  refine ⟨p, fun v => ?_⟩
  have eq : M.generate (frame (List.replicate n true) (frame (List.ofFn p) (Family.tape A v))) =
      List.ofFn (predictions G (padCoinPrefix (cap n) p) v) := hM ⟨n, p, v⟩
  rw [hp] at eq
  exact decode _ _ eq

theorem predictions_match (a : G.Key n) (z : Index A n) :
    (offsets A).propose (fun _ => true) z.1 z.2
      (predictions G a (move (anchor (A := A) z.2) z.1)) =
      G.propose (fun _ => true) z.1 z.2 a := by
  have e := alignment A z
  have q := Family.same_query _ _ _ _ _ e
  let v := move (anchor (A := A) z.2) z.1
  let f := fun k => G.propose (fun _ => false) v k a
  have eq := recover (fun _ => false) v f z.2
  change (offsets A).propose _ _ _ (learn (fun _ => false) v f) = _
  unfold Family.propose
  rw [q, e]
  exact eq

/-- The trainer may precompute the entire table without reading the
test query. A single fixed parameter and one scalar per node reproduce
any given clocked family on every sample. -/
theorem realize :
    ∃ (P : Polynomial Nat) (M : Generator), ∀ n, ∀ a : G.Key n,
      ∃ pick : Scalar n → Key P n, ∀ z : Index A n,
        (program A P M).propose (fun _ => true) z.1 z.2 (pick (anchor (A := A) z.2)) =
          G.propose (fun _ => true) z.1 z.2 a := by
  obtain ⟨P, M, gen⟩ := compile G
  refine ⟨P, M, fun n a => ?_⟩
  obtain ⟨p, hp⟩ := gen n a
  choose pick hs using choose_shift (n := n) P p
  refine ⟨pick, fun z => ?_⟩
  simp only [Family.propose, program, hs, restore_reference, hp]
  exact predictions_match G a z

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Panel.Trainer
