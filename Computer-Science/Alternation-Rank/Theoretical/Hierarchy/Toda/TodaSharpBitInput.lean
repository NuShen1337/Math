import Theoretical.Hierarchy.Toda.TodaSharpBitsModel
import Theoretical.Hierarchy.Advice.CountLookup
import Theoretical.Hierarchy.Advice.CountDigit
import Theoretical.Hierarchy.Toda.TodaUniform

namespace NPOracle.TodaExistential.Timed.CountAccess

open BitEmit BitOracleTime ThresholdEncoding SATQueryCertificate BitOracleCount
  RawSATBatch BinaryResidue Polynomial

theorem index_eq (i : Nat) (w : List Bool) : index (unary i ++ w) = i := by
  rw [index,first_ones,List.length_replicate]

theorem index_le (q : List Bool) : index q ≤ q.length := by
  induction q with
  | nil => exact le_rfl
  | cons b q ih =>
    cases b with
    | false => rw [show index (false::q) = 0 from index_eq 0 q]; exact Nat.zero_le _
    | true => exact Nat.succ_le_succ ih

theorem argument_eq (i : Nat) (w : List Bool) : argument (unary i ++ w) = w := by
  rw [argument,index_eq,← unary_length,List.drop_append_length]

theorem bit_eq (f : List Bool → Nat) (q : List Bool) :
    characteristic (bit f) q = (f (argument q)).testBit (index q) :=
  Bool.eq_iff_iff.mpr (@decide_eq_true_iff _ (Classical.propDecidable _))

theorem bit_query (f : List Bool → Nat) (i : Nat) (w : List Bool) :
    characteristic (bit f) (unary i ++ w) = (f w).testBit i := by
  rw [bit_eq,argument_eq,index_eq]

theorem read {A : Type} {s q : A → List Bool} (h : Writes s q) :
    Counts s (fun a => index (q a)) ∧ Writes s (fun a => argument (q a)) :=
  ⟨h.ones,h.drop (h.ones.add (Counts.constant _ 1))⟩

variable (cut : Nat) (p : Polynomial Nat)

def source (q : List Bool) :=
  if (argument q).length < cut then List.replicate cut true else argument q

def use (q : List Bool) := decide (cut ≤ (argument q).length)

noncomputable def fallback (q : List Bool) :=
  if (argument q).length < cut then (TodaCountLift.exactCount (argument q)).testBit (index q)
  else false

noncomputable def cap : Polynomial Nat := X + C cut

noncomputable def coins := p.comp (cap cut)

theorem range_source (q : List Bool) :
    cut ≤ (source cut q).length ∧ (source cut q).length ≤ (cap cut).eval q.length := by
  simp only [source,cap,eval_add,eval_X,eval_C]
  split
  · rw [List.length_replicate]; omega
  · unfold argument at *
    simp only [List.length_drop] at *
    omega

theorem enough (q : List Bool) :
    p.eval (source cut q).length ≤ (coins cut p).eval q.length := by
  rw [coins,eval_comp]
  exact nat_polynomial_eval_monotone p (range_source cut q).2

abbrev Inputs := Σ q : List Bool, Transcript ((coins cut p).eval q.length)

noncomputable def original (a : Inputs cut p) := beforeInput a.1 a.2

noncomputable def data (a : Inputs cut p) :=
  beforeInput (source cut a.1) (padCoinPrefix (enough cut p a.1) a.2)

noncomputable def prepared (a : Inputs cut p) :=
  CountDigit.packet (index a.1) (data cut p a) (use cut a.1) (fallback cut a.1)

theorem writer : Writes (original cut p) (prepared cut p) := by
  let s := original cut p
  obtain ⟨hq,ht⟩ := read_frame (s := s) (w := fun a => a.1) (r := fun a => List.ofFn a.2)
    (Writes.input s)
  obtain ⟨hi,hw⟩ := read hq
  have hc := Counts.constant s cut
  have raw : Writes s (fun a => source cut a.1) := by
    refine (Writes.branch (hw.length.lt hc) hc hw).eq fun a => ?_
    simp only [source,decide_eq_true_eq]
  have tape : Writes s (fun a => List.ofFn (padCoinPrefix (enough cut p a.1) a.2)) := by
    refine (ht.take (raw.length.eval p)).eq fun a => ?_
    obtain ⟨r,hr⟩ := RandomQuery.split_reserved (enough cut p a.1) a.2
    rw [hr]
    exact List.take_left' List.length_ofFn
  have body : Writes s (data cut p) := (raw.length.unary.append raw).append tape
  have table := hw.lookup_digit hi cut TodaCountLift.exactCount
  exact table.append ((hc.le hw.length).append (hi.unary.append body))

end NPOracle.TodaExistential.Timed.CountAccess
