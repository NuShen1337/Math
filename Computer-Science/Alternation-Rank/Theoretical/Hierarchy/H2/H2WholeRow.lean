import Theoretical.Hierarchy.H2.H2RowSearch

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search

open Polynomial BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  BatchAdvice RawParityWitnessVerifierTM LocalArithmetization BinaryIrreducible
  LocalCert AdaptiveSATBlocks

attribute [local irreducible] parityCircuit parityGateCircuit parityConstraints parityTailWidth
  degreeBound slots width adviceTapeCount

noncomputable section

namespace Family

open BinaryResidue.Uniform BinarySumCheckField

variable {Z : Type} {s : Z → List Bool} {m N : Z → Nat}

variable (A : PolynomialSATBatchDecision) {n : Nat}


def sampleWidth (n : Nat) := n * arity n + copies n * seeds A n

def packedSample (v : Sample A n) : Transcript (sampleWidth A n) :=
  fun j => (tape A v)[j.val]?.getD false

private theorem digits_eq {d : Nat} (l : List Bool) (e : l.length = d) :
    List.ofFn (fun j : Fin d => l[j.val]?.getD false) = l := by
  subst d
  apply List.ext_getElem
  · exact List.length_ofFn
  · intro i _ _
    simp

theorem packed_eq (v : Sample A n) : List.ofFn (packedSample A v) = tape A v :=
  digits_eq _ (by simp [sampleWidth, tape])

theorem sampleWidth_writer (hn : Counts s N) :
    Counts s (fun z => sampleWidth A (N z)) := by
  obtain ⟨_, _, bits, _⟩ := UniformLine.parameters hn
  exact bits.add ((repeats_writer hn).mul ((limit_writer hn).eval A.coins))

def packedRow (r : Tapes A n) : Transcript (trials A n * sampleWidth A n) :=
  tableEquiv _ _ fun i => packedSample A (r i)

abbrev ContextBits (n : Nat) := trials A n + trials A n * sampleWidth A n

def mark (i : Fin (trials A n)) : Transcript (trials A n) := fun j => decide (j = i)

/-- The auxiliary data keeps the sample index and all samples except
the current one. No entry in this string depends on the omitted sample. -/
def erase (r : Tapes A n) (i : Fin (trials A n)) : Transcript (ContextBits A n) :=
  pairEquiv _ _ (mark A i, tableEquiv _ _ fun j =>
    if j = i then fun _ => false else packedSample A (r j))

theorem erase_off : Empirical.OffDiagonal (erase (n := n) A) := by
  intro r i v
  have eq (j : Fin (trials A n)) :
      (if j = i then fun _ => false else packedSample A (Function.update r i v j)) =
        (if j = i then fun _ => false else packedSample A (r j)) := by
    by_cases h : j = i <;> simp [h]
  unfold erase
  rw [funext eq]

def fill (c : Transcript (ContextBits A n)) (v : Sample A n) :
    Transcript (trials A n * sampleWidth A n) :=
  let z := readPair (m := trials A n) c
  tableEquiv _ _ fun j => if z.1 j then packedSample A v else readTable z.2 j

theorem fill_erase (r : Tapes A n) (i : Fin (trials A n)) :
    fill A (erase A r i) (r i) = packedRow A r := by
  unfold fill erase packedRow
  rw [readPair_pairEquiv]
  apply congrArg (tableEquiv _ _)
  funext j
  simp only [readTable_tableEquiv, mark, decide_eq_true_eq]
  by_cases h : j = i <;> simp [h]

theorem fill_writer (hn : Counts s N)
    (c : ∀ z, Transcript (ContextBits A (N z))) (hc : Writes s (fun z => List.ofFn (c z)))
    (v : ∀ z, Sample A (N z)) (hv : Writes s (fun z => tape A (v z))) :
    Writes s (fun z => List.ofFn (fill A (c z) (v z))) := by
  let t := fun z => trials A (N z)
  have ht := copies_writer A hn
  have hw := sampleWidth_writer A hn
  obtain ⟨markTime, data⟩ := Writes.blocks (n := fun z => t z * sampleWidth A (N z)) ht hc
  apply flat_timed ht hw
  have col := Counts.column s t
  have b := Tests.digit (markTime.row t) (fun z => z.2) col
  have old := Writes.subrow (hw.row t) (bits := fun z =>
    (readPair (m := t z.1) (c z.1)).2) (data.row t) (fun z => z.2) col
  refine (Writes.branch b (hv.row t) old).eq fun z => ?_
  simp only [t]
  split
  · exact (packed_eq _ _).symm
  · rfl

variable (P : Polynomial Nat) (M : Generator)

def jointInput (a : Transcript (P.eval n)) (k : Fin (positions A n)) (q : List Bool)
    (v : Sample A n) (loc : Transcript (trials A n))
    (row : Transcript (trials A n * sampleWidth A n)) : List Bool :=
  frame (input A a k q v) (List.ofFn loc ++ List.ofFn row)

def ofRowProgram : Family A where
  bits n := P.eval n + ContextBits A n
  length := by
    intro X s N hn
    have ht := copies_writer A hn
    exact (hn.eval P).add (ht.add (ht.mul (sampleWidth_writer A hn)))
  generate n key k q v :=
    let a := readPair (m := P.eval n) key
    let u := restore A k v
    let loc := (readPair (m := trials A n) a.2).1
    let word := jointInput A P a.1 k q u loc (fill A a.2 u)
    fun j => (M.generate word)[j.val]?.getD false
  timed := by
    intro X s N hn x hx r hr i hi k hk a ha
    obtain ⟨aux, ctx⟩ := Writes.blocks (n := fun z => ContextBits A (N z)) (hn.eval P) ha
    have ht := copies_writer A hn
    have loc := (Writes.blocks (n := fun z => trials A (N z) * sampleWidth A (N z)) ht ctx).1
    have hq := occurrence_writer A hn x hx r hr i hi k hk
    have hview := tape_writer A hn x hx r hr i hi k hk
    have t := restore_writer A hn k hk _ hview
    have row := fill_writer A hn _ ctx _ t
    have len : Writes s (fun z => List.replicate (N z) true) := hn
    have slot : Writes s (fun z => List.replicate (k z).val true) := hk
    have word := (len.pair (aux.pair (slot.pair (hq.pair t)))).pair (loc.append row)
    have out := word.map (show Computes M.generate from ⟨M, rfl⟩)
    let w := fun z => width A (limit (N z))
    apply Writes.digits (width_writer A (limit_writer hn))
    exact (out.row w).bit (Counts.column s w)

def rowKey (a : Transcript (P.eval n)) (r : Tapes A n) (i : Fin (trials A n)) :
    (ofRowProgram A P M).Key n :=
  pairEquiv _ _ (a, erase A r i)

theorem rowKey_off (a : Transcript (P.eval n)) : Empirical.OffDiagonal (rowKey A P M a) := by
  intro r i v
  unfold rowKey
  rw [erase_off A r i v]

/-- The program sees all samples in order, the exact query, its slot,
and a one-hot marker for the current sample. -/
def jointAssignment (a : Transcript (P.eval n)) (r : Tapes A n) (i : Fin (trials A n))
    (k : Fin (positions A n)) : Assignment A n :=
  let q := occurrence A n (fun _ => true) (r i) k
  let word := jointInput A P a k q (r i) (mark A i) (packedRow A r)
  fun j => (M.generate word)[j.val]?.getD false

theorem joint_eq (a : Transcript (P.eval n)) (r : Tapes A n) (i : Fin (trials A n))
    (k : Fin (positions A n)) :
    (ofRowProgram A P M).propose (fun _ => true) (r i) k (rowKey A P M a r i) =
      jointAssignment A P M a r i k := by
  have id : (readPair (m := trials A n) (erase A r i)).1 = mark A i := by
    rw [erase, readPair_pairEquiv]
  simp only [propose, ofRowProgram, rowKey, readPair_pairEquiv, restore_reference, id,
    fill_erase, jointAssignment]

def jointPass (a : Transcript (P.eval n)) (t : Tag A n) (r : Tapes A n) :=
  ∃ g mask, check A n (fun _ => true) (r, t) g
    (mask, jointAssignment A P M a r) = true

theorem jointSuccess {p : Nat} {a : Transcript (P.eval n)} {t : Tag A n}
    (ht : Empirical.near (satisfiable (n := n) A) (trials A n) t.val)
    (freq : Fintype.card (Tapes A n) ≤ p * eventCount _ (jointPass A P M a t)) :
    (ofRowProgram A P M).rowSuccess n p := by
  apply (ofRowProgram A P M).rowSuccess_of_check (rowKey_off A P M a) ht
  refine freq.trans (Nat.mul_le_mul_left _ (eventCount_mono fun r ok => ?_))
  simpa only [certifies, joint_eq, jointPass] using ok

end Family
end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search
