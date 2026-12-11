import Theoretical.Hierarchy.H2.H2HadamardPlans
import Theoretical.Hierarchy.H2.H2WholeRow

namespace NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard

open WeakList BatchAdvice BitOracleTime BitEmit SATQueryCertificate RawSATBatch BinaryResidue
  AdaptiveSATBlocks Polynomial LocalCert

noncomputable section

def bits (w t : Nat) := t + (t + t * w)

variable {w t b : Nat}

def plan (v : Transcript (bits w t)) : Plan w t :=
  let p := readPair (m := t) (n := t + t * w) v
  let q := readPair (m := t) (n := t * w) p.2
  fun i => (p.1 i, q.1 i, readTable q.2 i)

theorem plan_onto : Function.Surjective (plan (t := t) (w := w)) := by
  intro v
  obtain ⟨rows, hr⟩ := H2Lowness.table_onto_bits t w fun i => (v i).2.2
  obtain ⟨q, hq⟩ := H2Lowness.pair_onto_bits t _ ((fun i => (v i).2.1), rows)
  obtain ⟨p, hp⟩ := H2Lowness.pair_onto_bits t _ ((fun i => (v i).1), q)
  exact ⟨p, by funext i; simp [plan, hp, hq, hr]⟩

/-- The predictor sees a mask as well as the ordinary search input.
Only its one-bit answer is used. -/
def predict (M : Generator) (a : List Bool) (r : Transcript w) : Bool :=
  decide (M.generate (frame a (List.ofFn r)) = [true])

variable {Z : Type} {s : Z → List Bool} {W T B : Z → Nat}

theorem flip_timed (hw : Counts s W) (v : ∀ z, Transcript (W z))
    (hv : Writes s (fun z => List.ofFn (v z))) (i : ∀ z, Fin (W z))
    (hi : Counts s (fun z => (i z).val)) :
    Writes s (fun z => List.ofFn (flipBit (v z) (i z))) := by
  apply Writes.digits hw
  have col := Counts.column s W
  have bit := Tests.digit (hv.row W) (fun z => z.2) col
  refine (bit.xor (col.equal (hi.row W))).same fun z => ?_
  simp only [flipBit, Fin.val_inj]
  by_cases eq : z.2 = i z.1 <;> simp [eq]

theorem bits_timed (hw : Counts s W) (ht : Counts s T) :
    Counts s (fun z => bits (W z) (T z)) :=
  ht.add (ht.add (ht.mul hw))

theorem read_timed (M : Generator) {a : Z → List Bool} (ha : Writes s a)
    (hw : Counts s W) (ht : Counts s T)
    (v : ∀ z, Transcript (bits (W z) (T z))) (hv : Writes s (fun z => List.ofFn (v z))) :
    Writes s (fun z => List.ofFn (read (predict M (a z)) (plan (w := W z) (t := T z) (v z)))) := by
  obtain ⟨onBits, tail⟩ := Writes.blocks (n := fun z => T z + T z * W z) ht hv
  obtain ⟨gs, masks⟩ := Writes.blocks (n := fun z => T z * W z) ht tail
  let p z := plan (w := W z) (t := T z) (v z)
  have col := Counts.column s T
  have on := Tests.digit (onBits.row T) (fun z => z.2) col
  apply Writes.digits hw
  have total := (Counts.bits ht (fun z i => (p z i).1) on).row W
  refine total.lt ((Counts.constant _ 2).mul (Counts.bits (ht.row W)
    (fun z i => vote (predict M (a z.1)) (p z.1 i) z.2) ?_))
  let J := fun z : Rows W => T z.1
  have j := Counts.column (rowInput s W) J
  have r := Writes.subrow ((hw.row W).row J) (m := fun z : Rows J => J z.1)
    ((masks.row W).row J) (fun z => z.2) j
  have step := flip_timed ((hw.row W).row J) _ r (fun z => z.1.2) ((Counts.column s W).row J)
  have query := ((ha.row W).row J).pair step
  have test := (query.map (show Computes M.generate from ⟨M, rfl⟩)).equalWord (Writes.fixed _ [true])
  exact (Tests.digit ((onBits.row W).row J) (fun z => z.2) j).and
    (test.xor (Tests.digit ((gs.row W).row J) (fun z => z.2) j))

def pool (f : Transcript w → Bool) (v : Transcript (b * bits w t)) : Transcript (b * w) :=
  tableEquiv b w fun j => read f (plan (readTable v j))

theorem pool_timed (M : Generator) {a : Z → List Bool} (ha : Writes s a)
    (hw : Counts s W) (ht : Counts s T) (hb : Counts s B)
    (v : ∀ z, Transcript (B z * bits (W z) (T z)))
    (hv : Writes s (fun z => List.ofFn (v z))) :
    Writes s (fun z => List.ofFn (pool (b := B z) (t := T z) (w := W z) (predict M (a z)) (v z))) := by
  have row := Writes.subrow ((bits_timed hw ht).row B) (bits := fun z => v z.1)
    (hv.row B) (fun z => z.2) (Counts.column s B)
  refine Family.flat_timed hb hw (fun z j =>
    read (predict M (a z)) (plan (readTable (v z) j))) ?_
  exact read_timed M (ha.row B) (hw.row B) (ht.row B) _ row

def budget (w p k : Nat) := k * size w p * bits w (size w p)

theorem size_timed {P : Z → Nat} (hw : Counts s W) (hp : Counts s P) :
    Counts s (fun z => size (W z) (P z)) := by
  simp only [size, pow_two]
  exact (Counts.constant s 2).mul (((Counts.constant s 8).mul hw |>.mul
    (hp.mul hp)).add (Counts.constant s 1))

theorem budget_timed {P K : Z → Nat} (hw : Counts s W) (hp : Counts s P)
    (hk : Counts s K) : Counts s (fun z => budget (W z) (P z) (K z)) :=
  let ht := size_timed hw hp
  (hk.mul ht).mul (bits_timed hw ht)

def orient {w : Nat} (s : Bool) (f : Transcript w → Bool) : Transcript w → Bool :=
  fun v => s ^^ f v

private def reflect {w t : Nat} (s : Bool) (v : Plan w t) : Plan w t :=
  fun i => ((v i).1, s ^^ (v i).2.1, (v i).2.2)

private theorem read_reflect {w t : Nat} (s : Bool) (f : Transcript w → Bool)
    (v : Plan w t) : read f (reflect s v) = read (orient s f) v := by
  have eq (i : Fin t) (j : Fin w) : vote f (reflect s v i) j = vote (orient s f) (v i) j := by
    simp only [orient, vote, reflect]
    rw [← Bool.xor_assoc, Bool.xor_comm _ s, Bool.xor_assoc]
  funext i
  simp only [read, eq, show ∀ j, (reflect s v j).1 = (v j).1 from fun _ => rfl]

/-- Every correlated target occurs in the list for its own predictor.
The one advice string is common to all predictors in the family. -/
theorem common_pool {w p k : Nat} {I : Type} [Fintype I] (s : Bool)
    (f : I → Transcript w → Bool) (x : I → Transcript w)
    (hp : 0 < p) (small : Fintype.card I < 2^k) :
    ∃ v : Transcript (budget w p k),
      ∀ i, bias p (orient s (f i)) (x i) → ∃ j : Fin (k * size w p),
        readTable (pool (t := size w p) (f i) v) j = x i := by
  obtain ⟨u, good⟩ := simultaneous (fun i => orient s (f i)) x hp small
  choose rows hrows using fun j => plan_onto (reflect s (u j))
  obtain ⟨v, hv⟩ := H2Lowness.table_onto_bits _ _ rows
  refine ⟨v, fun i ok => ?_⟩
  obtain ⟨j, hj⟩ := good i ok
  exact ⟨j, by rw [pool, readTable_tableEquiv, hv, hrows, read_reflect, hj]⟩

end
end NPOracle.TodaExistential.Timed.PaddedBatch.Uniform.Search.Hadamard
