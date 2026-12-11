import Theoretical.Source.SupportRegCSPAccessors

/-! One globally fixed FP reduction from encoded CNFs to gap graphs. The
Tseitin parser/normalizer and the padding ruler are fixed before any NuSeal
source circuit. Thus polynomial-time and output-size constants do not vary
with the source family. The exact three-gate frontend can feed this function. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
noncomputable section
namespace NuSeal.Exploration.SupportRegCSPBridge
open Complexity
open NuSeal.Compiler NuSeal.NandArithmetic SupportCNFBridge

/-- A single upstream padding algorithm and polynomial, shared by all inputs. -/
structure UniformPadding where
  run : List Bool → List Bool
  poly : Polynomial Nat
  mem_FP : run ∈ FP
  marked : ∀ x, run x = List.replicate (run x).length true
  length_eq : ∀ x, (run x).length = poly.eval x.length
  enough : ∀ x, 3*(redCNF x).length ≤ (run x).length
  positive : ∀ n, 0 < poly.eval n

/-- Existing upstream construction, chosen once globally, plus one positive pad edge. -/
def uniformPadding : UniformPadding := Classical.choice <| by
  obtain ⟨U,q,hU,hmark,hq,hle⟩ := exists_padRuler SAT.ThreeSAT.reduction_mem_FP 3
  refine ⟨⟨fun x => U x ++ [true], q+1,
    Cobham.appendFn_mem_FP hU (constFn_mem_FP [true]), ?_, ?_, ?_, ?_⟩⟩
  · intro x
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [List.replicate_succ', ← hmark x]
  · intro x
    simp [hq x]
  · intro x
    have h := length_le_length_encode (redCNF x)
    rw [← reduction_eq_encode x] at h
    have h' := hle x
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro n
    simp

/-- This is one fixed bit-string function; there is no circuit parameter. -/
def uniformGapEncoding : List Bool → List Bool :=
  gapAll algF algHd SAT.ThreeSAT.reduction uniformPadding.run

def uniformGapGraph (x : List Bool) : ConstraintGraph DinurAlpha :=
  gapAllG algF algHd uniformPadding.run (Φ := redCNF) x

theorem uniformGapEncoding_eq (x : List Bool) :
    uniformGapEncoding x = encGraph (uniformGapGraph x) :=
  gapAll_eq algF algHd SAT.ThreeSAT.reduction uniformPadding.run
    reduction_eq_encode redCNF_is3CNF uniformPadding.marked uniformPadding.enough x

/-- A single global FP proof, before choosing any source circuit or security parameter. -/
theorem uniformGapEncoding_mem_FP : uniformGapEncoding ∈ FP := by
  obtain ⟨p,hp⟩ := Cobham.output_length_poly_of_mem_FP SAT.ThreeSAT.reduction_mem_FP
  exact gapAll_mem_FP algF algHd SAT.ThreeSAT.reduction uniformPadding.run
    SAT.ThreeSAT.reduction_mem_FP uniformPadding.mem_FP reduction_eq_encode
    redCNF_is3CNF uniformPadding.marked uniformPadding.enough p uniformPadding.poly hp
    uniformPadding.length_eq

/-- Apply the global graph map to the actual support-CNF serializer. -/
def uniformSourceRegCSP {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    RegCSP DinurAlpha :=
  (uniformGapGraph (SAT.CNF.encode (supportCNF f key))).preprocess family

/-- Tseitin normalization preserves the exact original support language. -/
theorem normalized_support_iff {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    (redCNF (SAT.CNF.encode (supportCNF f key))).Satisfiable ↔ InSupport f key := by
  rw [satisfiable_redCNF_iff, SAT.CNFSAT.encode_mem_language_iff,
    supportCNF_satisfiable_iff]
  rfl

theorem uniformSourceRegCSP_complete {r k : Nat} (f : Circuit (1+r) k)
    (key : Fin k → Bool) (h : InSupport f key) :
    (uniformSourceRegCSP f key).Satisfiable := by
  apply ConstraintGraph.satisfiable_preprocess_of_satisfiable
  exact satisfiable_gapAllG algF algHd uniformPadding.run redCNF_is3CNF
    uniformPadding.enough _ ((normalized_support_iff f key).mpr h)

theorem exists_uniform_regularGap :
    ∃ gap : ℚ, 0 < gap ∧ ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool),
      ¬ InSupport f key → gap ≤ (uniformSourceRegCSP f key).unsatVal := by
  obtain ⟨gap,hg0,hglt⟩ := exists_rat_btwn regularGap_pos
  refine ⟨gap,by exact_mod_cast hg0,?_⟩
  intro r k f key h
  have hbad : ¬ (redCNF (SAT.CNF.encode (supportCNF f key))).Satisfiable :=
    fun hh => h ((normalized_support_iff f key).mp hh)
  have hamp := gap_le_unsatVal_gapAllG algF algHd uniformPadding.run redCNF_is3CNF
    uniformPadding.enough _ hbad
  have hpre := (uniformGapGraph (SAT.CNF.encode (supportCNF f key))).le_unsatVal_preprocess family
  have hmul : ConstraintGraph.preprocessConst family DinurAlpha *
        ((Dinur.amplifier family).gap : ℝ) ≤
      (((uniformSourceRegCSP f key).unsatVal : ℚ) : ℝ) := by
    apply le_trans _ hpre
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hamp)
      (le_of_lt (Dinur.preprocessConst_pos family))
  exact_mod_cast le_trans (le_of_lt hglt) hmul

/-- Global gap size depends only on the original serialized input length. -/
theorem uniformGapGraph_numEdges (x : List Bool) :
    (uniformGapGraph x).numEdges = gapNumEdges uniformPadding.poly x.length := by
  rw [uniformGapGraph, gapAllG, numEdges_iterStep,
    ConstraintGraph.numEdges_padGraph, numEdges_baseCSP,
    max_eq_left (uniformPadding.enough x), uniformPadding.length_eq, gapNumEdges]

theorem uniformSourceRegCSP_order {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    (uniformSourceRegCSP f key).graph.order =
      2*gapNumEdges uniformPadding.poly (SAT.CNF.encode (supportCNF f key)).length := by
  rw [uniformSourceRegCSP, ConstraintGraph.order_preprocess, uniformGapGraph_numEdges]

theorem uniformSourceRegCSP_order_key_independent {r k : Nat} (f : Circuit (1+r) k)
    (key other : Fin k → Bool) :
    (uniformSourceRegCSP f key).graph.order = (uniformSourceRegCSP f other).graph.order := by
  rw [uniformSourceRegCSP_order, uniformSourceRegCSP_order,
    supportCNF_encode_length_key_independent f key other]

theorem uniformSourceRegCSP_degree {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    (uniformSourceRegCSP f key).graph.deg = degree := by
  exact ConstraintGraph.deg_preprocess _ family

theorem uniformSourceRegCSP_order_pos {r k : Nat} (f : Circuit (1+r) k) (key : Fin k → Bool) :
    0 < (uniformSourceRegCSP f key).graph.order := by
  rw [uniformSourceRegCSP_order]
  exact Nat.mul_pos (by decide) (gapNumEdges_pos (uniformPadding.positive _))

/-- The exact seeded three-NAND frontend is accepted by this same global algorithm. -/
theorem uniformGapEncoding_seeded {r k : Nat} (f : Circuit (1+r) k)
    (key : Fin k → Bool) (seed : Bool) :
    uniformGapEncoding
      (List.ofFn ((supportEncodingCircuitSeeded f).eval (Fin.lastCases seed key))) =
    encGraph (uniformGapGraph (SAT.CNF.encode (supportCNF f key))) := by
  rw [supportEncodingCircuitSeeded_eval_lastCases, uniformGapEncoding_eq]

/-- One polynomial bounds true regular graph order across every source circuit. -/
theorem uniformSourceRegCSP_order_polynomial :
    ∃ A B : Nat, ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool),
      (uniformSourceRegCSP f key).graph.order ≤ A*(f.gates+f.wires+k+2)^B := by
  obtain ⟨A,B,hAB⟩ := gapNumEdges_polyBounded uniformPadding.poly
  refine ⟨2*A*61^B,2*B,?_⟩
  intro r k f key
  let n := f.gates+f.wires+k+2
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hcl : 3*f.gates+1+k ≤ 3*n := by dsimp [n]; omega
  have hwi : 6*f.wires+14 ≤ 20*n := by dsimp [n]; omega
  have henc := supportCNF_encode_length_bound f key
  have hprod := Nat.mul_le_mul hcl hwi
  have hlen : (SAT.CNF.encode (supportCNF f key)).length + 1 ≤ 61*n^2 := by
    have hs : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
    nlinarith
  rw [uniformSourceRegCSP_order]
  calc
    2*gapNumEdges uniformPadding.poly (SAT.CNF.encode (supportCNF f key)).length
        ≤ 2*(A*((SAT.CNF.encode (supportCNF f key)).length+1)^B) :=
      Nat.mul_le_mul_left 2 (hAB _)
    _ ≤ 2*(A*(61*n^2)^B) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hlen B))
    _ = (2*A*61^B)*n^(2*B) := by rw [mul_pow, ← pow_mul]; ring

/-- All constants, including the FP graph algorithm, precede every source instance. -/
theorem support_to_uniform_regular_gap :
    uniformGapEncoding ∈ FP ∧ ∃ gap : ℚ, 0 < gap ∧ ∃ A B : Nat,
      ∀ (r k : Nat) (f : Circuit (1+r) k) (key : Fin k → Bool),
        (InSupport f key → (uniformSourceRegCSP f key).Satisfiable) ∧
        (¬ InSupport f key → gap ≤ (uniformSourceRegCSP f key).unsatVal) ∧
        (uniformSourceRegCSP f key).graph.deg = degree ∧
        (uniformSourceRegCSP f key).graph.order ≤ A*(f.gates+f.wires+k+2)^B := by
  obtain ⟨gap,hgap,hsound⟩ := exists_uniform_regularGap
  obtain ⟨A,B,hbound⟩ := uniformSourceRegCSP_order_polynomial
  exact ⟨uniformGapEncoding_mem_FP,gap,hgap,A,B,fun r k f key =>
    ⟨uniformSourceRegCSP_complete f key,hsound r k f key,
      uniformSourceRegCSP_degree f key,hbound r k f key⟩⟩

end NuSeal.Exploration.SupportRegCSPBridge
