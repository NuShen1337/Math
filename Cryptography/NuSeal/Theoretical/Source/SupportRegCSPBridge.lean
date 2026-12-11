import Theoretical.Source.SupportCNFBridgeSeeded
import Complexitylib.Classes.PCP.Internal.AlgPCP
import Complexitylib.Classes.P.StringAccess

/-! The actual compiled support clauses, actual upstream gapAll graph and its
actual regular preprocessing. Constants are fixed before the source circuit.
This file does not assert an FP implementation of the final cover incidence. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
noncomputable section
namespace NuSeal.Exploration.SupportRegCSPBridge
open NuSeal.Compiler NuSeal.NandArithmetic
open SupportCNFBridge
open Complexity

/-- Read exactly the source key bits, with the upstream false default. -/
def keyOf (k : Nat) (x : List Bool) : Fin k → Bool :=
  fun i => SAT.Assignment.get x i.val

@[simp] theorem keyOf_ofFn {k : Nat} (key : Fin k → Bool) :
    keyOf k (List.ofFn key) = key := by
  funext i
  simp [keyOf, SAT.Assignment.get]

/-- The same support CNF, with no new acceptance condition. -/
def sourceFormula {r k : Nat} (f : Circuit (1+r) k) (x : List Bool) : SAT.CNF :=
  supportCNF f (keyOf k x)

def sourceEncoding {r k : Nat} (f : Circuit (1+r) k) (x : List Bool) : List Bool :=
  SAT.CNF.encode (sourceFormula f x)

theorem sourceEncoding_mem_FP {r k : Nat} (f : Circuit (1+r) k) :
    sourceEncoding f ∈ FP := by
  have hs (s : BitSource k) :
      (fun x : List Bool => [s.eval (keyOf k x)]) ∈ FP := by
    cases s with
    | constant b => exact constFn_mem_FP [b]
    | key i =>
      exact getBit_mem_FP id_mem_FP (UnaryFn.const i.val)
  have ht (ts : List (BitSource k)) :
      (fun x : List Bool => ts.map (BitSource.eval (keyOf k x))) ∈ FP := by
    induction ts with
    | nil => exact constFn_mem_FP []
    | cons s ts ih =>
      exact Cobham.appendFn_mem_FP (hs s) ih
  apply mem_FP_of_eq (ht (supportTemplate f))
  intro x
  exact supportTemplate_eval f (keyOf k x)

def clauseCount {r k : Nat} (f : Circuit (1+r) k) : Nat := 3*f.gates+1+k

theorem sourceFormula_length {r k : Nat} (f : Circuit (1+r) k) (x : List Bool) :
    (sourceFormula f x).length = clauseCount f := by
  simp only [sourceFormula, supportCNF, formula, List.length_map]
  exact supportClauses_length f _

def pad {r k : Nat} (f : Circuit (1+r) k) (_x : List Bool) : List Bool :=
  List.replicate (3*clauseCount f) true

theorem pad_length {r k : Nat} (f : Circuit (1+r) k) (x : List Bool) :
    (pad f x).length = 3*clauseCount f := List.length_replicate

theorem pad_mark {r k : Nat} (f : Circuit (1+r) k) (x : List Bool) :
    pad f x = List.replicate (pad f x).length true := by simp [pad]

theorem pad_le {r k : Nat} (f : Circuit (1+r) k) (x : List Bool) :
    3*(sourceFormula f x).length ≤ (pad f x).length := by
  rw [sourceFormula_length, pad_length]

def sourceGapEncoding {r k : Nat} (f : Circuit (1+r) k) : List Bool → List Bool :=
  gapAll algF algHd (sourceEncoding f) (pad f)

def sourceGapGraph {r k : Nat} (f : Circuit (1+r) k) (x : List Bool) :
    ConstraintGraph DinurAlpha :=
  gapAllG algF algHd (pad f) (Φ := sourceFormula f) x

/-- The upstream algorithm writes the exact semantic gap graph of these clauses. -/
theorem sourceGapEncoding_eq {r k : Nat} (f : Circuit (1+r) k) (x : List Bool) :
    sourceGapEncoding f x = encGraph (sourceGapGraph f x) :=
  gapAll_eq algF algHd (sourceEncoding f) (pad f) (fun _ => rfl)
    (fun _ => supportCNF_is3CNF f _) (pad_mark f) (pad_le f) x

/-- An actual FP function of the runtime key, for each fixed source circuit. -/
theorem sourceGapEncoding_mem_FP {r k : Nat} (f : Circuit (1+r) k) :
    sourceGapEncoding f ∈ FP := by
  apply gapAll_mem_FP algF algHd (sourceEncoding f) (pad f)
    (sourceEncoding_mem_FP f) (constFn_mem_FP _) (fun _ => rfl)
    (fun _ => supportCNF_is3CNF f _) (pad_mark f) (pad_le f)
    (Polynomial.C ((3*f.gates+1+k)*(6*f.wires+14)))
    (Polynomial.C (3*clauseCount f))
  · intro x
    simpa only [Polynomial.eval_C, sourceEncoding, sourceFormula] using
      supportCNF_encode_length_bound f (keyOf k x)
  · intro x
    simp [pad]

/-- The single fixed expander family used by the actual reduction. -/
def family : ExpanderFamily := algF.toFamily algHd

/-- Regularization applied to the actual amplified graph. -/
def sourceRegCSP {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    RegCSP DinurAlpha := (sourceGapGraph f (List.ofFn key)).preprocess family

/-- Actual support is the YES language. -/
def InSupport {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) : Prop :=
  ∃ tape : Fin r → Bool, f.eval (Fin.append (fun _ : Fin 1 => false) tape) = key

theorem sourceRegCSP_complete {r k : Nat} (f : Circuit (1+r) k)
    (key : Fin k → Bool) (h : InSupport f key) :
    (sourceRegCSP f key).Satisfiable := by
  apply ConstraintGraph.satisfiable_preprocess_of_satisfiable
  apply satisfiable_gapAllG algF algHd (pad f)
    (fun _ => supportCNF_is3CNF f _) (pad_le f)
  simpa only [sourceFormula, keyOf_ofFn] using
    (supportCNF_satisfiable_iff f key).mpr h

/-- Regularization costs a fixed positive real constant. -/
theorem regularGap_pos :
    0 < ConstraintGraph.preprocessConst family DinurAlpha *
      ((Dinur.amplifier family).gap : ℝ) := by
  exact mul_pos (Dinur.preprocessConst_pos family)
    (by exact_mod_cast (Dinur.amplifier family).gap_pos)

/-- One positive rational gap works before every circuit, arity and key. -/
theorem exists_fixed_regularGap :
    ∃ gap : ℚ, 0 < gap ∧ ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool),
      ¬ InSupport f key → gap ≤ (sourceRegCSP f key).unsatVal := by
  obtain ⟨gap, hg0, hglt⟩ := exists_rat_btwn regularGap_pos
  refine ⟨gap, by exact_mod_cast hg0, ?_⟩
  intro r k f key h
  have hbad : ¬ (sourceFormula f (List.ofFn key)).Satisfiable := by
    simpa only [sourceFormula, keyOf_ofFn, supportCNF_satisfiable_iff, InSupport] using h
  have hamp := gap_le_unsatVal_gapAllG algF algHd (pad f)
    (fun _ => supportCNF_is3CNF f _) (pad_le f) (List.ofFn key) hbad
  have hpre := (sourceGapGraph f (List.ofFn key)).le_unsatVal_preprocess family
  have hmul : ConstraintGraph.preprocessConst family DinurAlpha *
        ((Dinur.amplifier family).gap : ℝ) ≤
      (((sourceRegCSP f key).unsatVal : ℚ) : ℝ) := by
    apply le_trans _ hpre
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hamp)
      (le_of_lt (Dinur.preprocessConst_pos family))
  exact_mod_cast le_trans (le_of_lt hglt) hmul

/-- Exact actual edge count, including every padding edge and amplification round. -/
theorem sourceGapGraph_numEdges {r k : Nat} (f : Circuit (1+r) k) (x : List Bool) :
    (sourceGapGraph f x).numEdges =
      Dinur.edgeFactor family (qOf algF algHd) ^ rulerLen (3*clauseCount f) *
        (3*clauseCount f) := by
  rw [sourceGapGraph, gapAllG, numEdges_iterStep,
    ConstraintGraph.numEdges_padGraph, numEdges_baseCSP,
    sourceFormula_length, pad_length, max_self]
  rfl

def degree : Nat := 2+2*family.degree

theorem sourceRegCSP_degree {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    (sourceRegCSP f key).graph.deg = degree := by
  exact ConstraintGraph.deg_preprocess _ family

theorem sourceRegCSP_order {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    (sourceRegCSP f key).graph.order =
      2*(Dinur.edgeFactor family (qOf algF algHd) ^ rulerLen (3*clauseCount f) *
        (3*clauseCount f)) := by
  rw [sourceRegCSP, ConstraintGraph.order_preprocess, sourceGapGraph_numEdges]

/-- All runtime keys for the same circuit have exactly the same regular graph order. -/
theorem sourceRegCSP_order_key_independent {r k : Nat} (f : Circuit (1+r) k)
    (key other : Fin k → Bool) :
    (sourceRegCSP f key).graph.order = (sourceRegCSP f other).graph.order := by
  rw [sourceRegCSP_order, sourceRegCSP_order]

/-- The actual output regular graph always has vertices, including r=0 and k=0. -/
theorem sourceRegCSP_order_pos {r k : Nat} (f : Circuit (1+r) k)
    (key : Fin k → Bool) : 0 < (sourceRegCSP f key).graph.order := by
  rw [sourceRegCSP_order]
  apply Nat.mul_pos (by decide)
  apply Nat.mul_pos
  · exact Nat.pow_pos (one_le_edgeFactor algF algHd)
  · unfold clauseCount
    omega

def orderBound (n : Nat) : Nat :=
  2*((18*n+1)^growthExp algF algHd*(9*n))

/-- Polynomial in genuine source circuit gates and key width, not a surrogate graph. -/
theorem sourceRegCSP_order_le {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    (sourceRegCSP f key).graph.order ≤ orderBound (f.gates+k+1) := by
  rw [sourceRegCSP_order, orderBound]
  have hm : 3*clauseCount f ≤ 9*(f.gates+k+1) := by unfold clauseCount; omega
  have hp := pow_edgeFactor_le algF algHd (3*clauseCount f)
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul _ hm
  apply le_trans hp
  apply Nat.pow_le_pow_left
  omega

theorem orderBound_polyBounded : PolyBounded orderBound := by
  apply PolyBounded.mul (PolyBounded.const 2)
  apply PolyBounded.mul
  · apply PolyBounded.pow
    exact PolyBounded.add (PolyBounded.mul (PolyBounded.const 18) PolyBounded.id)
      (PolyBounded.const 1)
  · exact PolyBounded.mul (PolyBounded.const 9) PolyBounded.id

/-- Fixed alphabet, fixed degree and fixed positive rational gap, with actual graph size. -/
theorem support_to_actual_regular_gap :
    ∃ gap : ℚ, 0 < gap ∧ ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool),
      (InSupport f key → (sourceRegCSP f key).Satisfiable) ∧
      (¬ InSupport f key → gap ≤ (sourceRegCSP f key).unsatVal) ∧
      (sourceRegCSP f key).graph.deg = degree ∧
      (sourceRegCSP f key).graph.order ≤ orderBound (f.gates+k+1) := by
  obtain ⟨gap,hgap,hsound⟩ := exists_fixed_regularGap
  exact ⟨gap,hgap,fun r k f key => ⟨sourceRegCSP_complete f key,
    hsound r k f key,sourceRegCSP_degree f key,sourceRegCSP_order_le f key⟩⟩

end NuSeal.Exploration.SupportRegCSPBridge
