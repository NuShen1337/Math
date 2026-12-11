import Theoretical.Source.EncodedCoverAccess
import Theoretical.Source.EncodedCoverKernel

/-! A single input-uniform bit query for the canonical cover incidence.
Input is pair unaryFiniteMode (pair encodedCNF nestedUnaryTriples).
Each triple is (edgeVertex, edgeDart, targetQuestion). All modes are fixed
before the input. Rotation is queried from the graph; no vertex permutation
or input-dependent lookup table is supplied as advice. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportRegCSPBridge
variable [NumEnc DinurAlpha]

local instance : NeZero alphabet := ⟨Nat.ne_of_gt (Fintype.card_pos (α := DinurAlpha))⟩
local instance : NeZero degree := ⟨by unfold degree; omega⟩

abbrev QueryMode (t : Nat) := Mode alphabet degree t

def querySource (z : List Bool) : List Bool := pairFst (pairSnd z)
def queryNumbers (z : List Bool) : List Bool := pairSnd (pairSnd z)
def queryNumber (j : Nat) (z : List Bool) : Nat := numberAt j (queryNumbers z)

omit [NumEnc DinurAlpha] in
theorem querySource_mem_FP : querySource ∈ FP :=
  mem_FP_of_eq (mem_FP_comp Cobham.sndBlock_mem_FP Cobham.fstBlock_mem_FP)
    (fun z => by simp only [Function.comp_apply,querySource])

omit [NumEnc DinurAlpha] in
theorem queryNumbers_mem_FP : queryNumbers ∈ FP :=
  mem_FP_of_eq (mem_FP_comp Cobham.sndBlock_mem_FP Cobham.sndBlock_mem_FP)
    (fun z => by simp only [Function.comp_apply,queryNumbers])

omit [NumEnc DinurAlpha] in
theorem queryNumber_unary (j : Nat) : UnaryFn (queryNumber j) :=
  (numberAt_unary j).comp queryNumbers_mem_FP

def endpointNum (s : Fin 2) (x : List Bool) (v d : Nat) : Nat :=
  if s=0 then v else neighborNum x v d

omit [NumEnc DinurAlpha] in
theorem endpointNum_unary (s : Fin 2) {X : List Bool → List Bool} {v d : List Bool → Nat}
    (hX : X ∈ FP) (hv : UnaryFn v) (hd : UnaryFn d) :
    UnaryFn (fun z => endpointNum s (X z) (v z) (d z)) := by
  by_cases hs : s=0
  · simpa only [endpointNum,hs,ite_true] using hv
  · simpa only [endpointNum,hs,ite_false] using neighborNum_unary hX hv hd

def queryFeature (t : Nat) (m : QueryMode t) (z : List Bool) : Feature alphabet t → Bool
  | .inl (i,a,b) => diagonalBit (querySource z) (queryNumber (3*i.val) z)
      (queryNumber (3*i.val+1) z) a b
  | .inr i =>
    match m.2.2.2 with
    | .inl _ => decide (queryNumber (3*i.val+2) z =
        endpointNum (m.1 i) (querySource z) (queryNumber (3*i.val) z)
          (queryNumber (3*i.val+1) z)*degree + (m.2.1 i).val)
    | .inr _ => decide (queryNumber (3*i.val+2) z =
        queryNumber (3*i.val) z*degree+queryNumber (3*i.val+1) z)

theorem queryFeature_mem_FP (t : Nat) (m : QueryMode t) (f : Feature alphabet t) :
    (fun z => [queryFeature t m z f]) ∈ FP := by
  cases f with
  | inl p =>
    exact diagonalBit_mem_FP querySource_mem_FP (queryNumber_unary _) (queryNumber_unary _) p.2.1 p.2.2
  | inr i =>
    cases hm : m.2.2.2 with
    | inl a =>
      have h := (FPPred.eq (queryNumber_unary (3*i.val+2))
        (((endpointNum_unary (m.1 i) querySource_mem_FP (queryNumber_unary (3*i.val))
          (queryNumber_unary (3*i.val+1))).mul (UnaryFn.const degree)).add
          (UnaryFn.const ((m.2.1 i).val)))).flag_mem_FP
      simpa only [queryFeature,hm] using h
    | inr b =>
      have h := (FPPred.eq (queryNumber_unary (3*i.val+2))
        (((queryNumber_unary (3*i.val)).mul (UnaryFn.const degree)).add
          (queryNumber_unary (3*i.val+1)))).flag_mem_FP
      simpa only [queryFeature,hm] using h

/-- The total incidence query, before the full-dimension local-empty mask. -/
def coreQuery (t : Nat) (z : List Bool) : Bool :=
  let m : QueryMode t := finiteMode z
  kernel (A := alphabet) (D := degree) (t := t) (Fintype.card_pos (α := DinurAlpha)) m (queryFeature t m z)

/-- One globally fixed FP machine for all source sizes and all descriptors. -/
theorem coreQuery_mem_FP (t : Nat) : (fun z => [coreQuery t z]) ∈ FP := by
  have h (m : QueryMode t) :
      (fun z => [kernel (A := alphabet) (D := degree) (t := t) (Fintype.card_pos (α := DinurAlpha)) m (queryFeature t m z)]) ∈ FP := by
    have hh := kernel_mem_FP (A := alphabet) (D := degree) (t := t) (Fintype.card_pos (α := DinurAlpha)) m
      (fun f z => queryFeature t m z f) (fun f => queryFeature_mem_FP t m f)
    exact hh
  have h := select_finite_bool_mem_FP (finiteMode (ι := QueryMode t)) finiteMode_pred
    (fun m z => kernel (A := alphabet) (D := degree) (t := t) (Fintype.card_pos (α := DinurAlpha)) m (queryFeature t m z)) h
  apply mem_FP_of_eq h
  intro z
  simp only [coreQuery]

theorem coreQuery_pred (t : Nat) : FPPred (fun z => coreQuery t z=true) :=
  FPPred.of_flag (coreQuery_mem_FP t)

/-- Public descriptor constructor. -/
def encodeQuery (t : Nat) (m : QueryMode t) (x : List Bool) (v : Fin (3*t) → Nat) : List Bool :=
  pair (List.replicate ((Fintype.equivFin (QueryMode t)) m).val true)
    (pair x (encodeNumbers (List.ofFn v)))

omit [NumEnc DinurAlpha] in
@[simp] theorem querySource_encodeQuery (t : Nat) (m : QueryMode t) (x : List Bool)
    (v : Fin (3*t) → Nat) : querySource (encodeQuery t m x v)=x := by
  simp [querySource,encodeQuery,pairFst_pair,pairSnd_pair]

omit [NumEnc DinurAlpha] in
@[simp] theorem queryNumber_encodeQuery (t : Nat) (m : QueryMode t) (x : List Bool)
    (v : Fin (3*t) → Nat) (i : Fin (3*t)) : queryNumber i.val (encodeQuery t m x v)=v i := by
  simp [queryNumber,queryNumbers,encodeQuery,pairSnd_pair,numberAt_encodeNumbers]

@[simp] theorem coreQuery_encodeQuery (t : Nat) (m : QueryMode t) (x : List Bool)
    (v : Fin (3*t) → Nat) :
    coreQuery t (encodeQuery t m x v) = kernel (A := alphabet) (D := degree) (t := t) (Fintype.card_pos (α := DinurAlpha)) m
      (queryFeature t m (encodeQuery t m x v)) := by
  simp only [coreQuery,encodeQuery,finiteMode_encode]

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.coreQuery_mem_FP
