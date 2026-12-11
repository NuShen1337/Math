import Theoretical.Source.EncodedCoverCompleteQuery
import Theoretical.Source.EncodedCoverEndpoint
import Theoretical.Source.EncodedCoverPublic
import Theoretical.Source.EncodedCoverShape

/-! Exact source-specific canonical row/column descriptors for the single
uniform cover predicate. The only reindexing is public finite indexing. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
attribute [local irreducible] Fintype.card
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportRegCSPBridge RegularConstraintGame ProjectionCover ProjectionGameRepetition Classical
variable [NumEnc DinurAlpha]
local instance : NeZero alphabet := ⟨Nat.ne_of_gt (Fintype.card_pos (α := DinurAlpha))⟩
local instance : NeZero degree := ⟨by unfold degree; omega⟩

omit [NumEnc DinurAlpha] in
@[simp] theorem castMode_refl {A D t : Nat} (m : Mode A D t) : castMode rfl m=m := rfl

/-- A public row and column give a concrete encoded query. -/
def publicQueryInput {V D t : Nat} (hD : D=degree)
    (e : Fin ((edgeCount V D)^t)) (s : Finset (Fin (alphabet^t)))
    (c : Column ((V*D)^t) ((V*D)^t) (alphabet^t) ((alphabet*alphabet)^t))
    (x : List Bool) : List Bool :=
  let m := castMode (A := alphabet) (D := D) (D' := degree) (t := t) hD
    (publicMode (V := V) (D := D) (A := alphabet) (t := t) e s c)
  pair (List.replicate ((Fintype.equivFin (QueryMode t)) m).val true)
    (pair x (encodeNumbers (descriptors (V := V) (D := D) (A := alphabet) (t := t) e c)))

/-- Generic numeric atomic equations suffice for the already implemented query. -/
theorem coreQuery_public_eq {V D t : Nat} (hD : D=degree) (g : Data V D alphabet)
    (e : Fin ((edgeCount V D)^t)) (s : Finset (Fin (alphabet^t)))
    (c : Column ((V*D)^t) ((V*D)^t) (alphabet^t) ((alphabet*alphabet)^t))
    (x : List Bool)
    (hrel : ∀ p a b,
      diagonalBit x (finProdFinEquiv.symm p).1.val (finProdFinEquiv.symm p).2.val a b = g.constraint p a b)
    (hend : ∀ p side,
      endpointNum side x (finProdFinEquiv.symm p).1.val (finProdFinEquiv.symm p).2.val =
        (endpoint g p side).val) :
    coreQuery t (publicQueryInput hD e s c x)=
      incidence (repeated (game g (Fintype.card_pos (α := DinurAlpha))) t) e s c := by
  subst D
  let m : QueryMode t := publicMode (A := alphabet) e s c
  let z := publicQueryInput rfl e s c x
  have hs : querySource z=x := by
    simp only [z,publicQueryInput,querySource,pairSnd_pair,pairFst_pair]
  have hv (i : Fin t) : queryNumber (3*i.val) z=(finProdFinEquiv.symm (rowEdges e i).1).1.val := by
    simp only [z,publicQueryInput,queryNumber,queryNumbers,pairSnd_pair]
    exact descriptor_vertex (A := alphabet) e c i
  have hd (i : Fin t) : queryNumber (3*i.val+1) z=(finProdFinEquiv.symm (rowEdges e i).1).2.val := by
    simp only [z,publicQueryInput,queryNumber,queryNumbers,pairSnd_pair]
    exact descriptor_dart (A := alphabet) e c i
  have hq (i : Fin t) : queryNumber (3*i.val+2) z=(columnQuestions (A := alphabet) c i).val := by
    simp only [z,publicQueryInput,queryNumber,queryNumbers,pairSnd_pair]
    exact descriptor_question (A := alphabet) e c i
  have hf : queryFeature t m z =
      semanticFeature g (Fintype.card_pos (α := DinurAlpha)) (rowEdges e) (columnQuestions (A := alphabet) c) (columnAnswer (A := alphabet) c) := by
    funext f
    cases f with
    | inl p =>
      rcases p with ⟨i,a,b⟩
      simp only [queryFeature,semanticFeature,hs,hv,hd]
      exact hrel _ a b
    | inr i =>
      cases ha : columnAnswer (A := alphabet) c with
      | inl a =>
        simp only [queryFeature,m,publicMode,ha,semanticFeature,hs,hv,hd,hq,hend,game_left_edge]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,beq_iff_eq,Fin.ext_iff]
        change (columnQuestions (A := alphabet) c i).val = (endpoint g (rowEdges e i).1 (rowEdges e i).2.1).val*degree+(rowEdges e i).2.2.val ↔
          (columnQuestions (A := alphabet) c i).val = (rowEdges e i).2.2.val+degree*(endpoint g (rowEdges e i).1 (rowEdges e i).2.1).val
        simp only [Nat.add_comm,Nat.mul_comm]
      | inr a =>
        simp only [queryFeature,m,publicMode,ha,semanticFeature,hv,hd,hq,game_right_edge]
        have hp := congrArg Fin.val (finProdFinEquiv.apply_symm_apply ((rowEdges e i).1))
        have hp' : (finProdFinEquiv.symm (rowEdges e i).1).1.val*degree+
            (finProdFinEquiv.symm (rowEdges e i).1).2.val = (rowEdges e i).1.val := by
          change (finProdFinEquiv.symm (rowEdges e i).1).2.val+
            degree*(finProdFinEquiv.symm (rowEdges e i).1).1.val=(rowEdges e i).1.val at hp
          simpa only [Nat.add_comm,Nat.mul_comm] using hp
        rw [hp']
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,beq_iff_eq,Fin.ext_iff]
  have hm : (finiteMode z : QueryMode t)=m := by
    simp only [z,publicQueryInput,finiteMode_encode,castMode_refl,m]
  change kernel (A := alphabet) (D := degree) (t := t) (Fintype.card_pos (α := DinurAlpha))
    (finiteMode z) (queryFeature t (finiteMode z) z) = _
  rw [hm,hf]
  exact publicMode_kernel_eq g (Fintype.card_pos (α := DinurAlpha)) e s c

omit [NumEnc DinurAlpha] in
/-- The actual source graph's degree is the one globally fixed degree. -/
theorem sourceDegree (x : List Bool) : ((uniformGapGraph x).preprocess family).graph.deg=degree :=
  ConstraintGraph.deg_preprocess (uniformGapGraph x) family

/-- The same semantic base game with its fixed alphabet size named explicitly. -/
def sourceGame (x : List Bool) :
    Game (((uniformGapGraph x).preprocess family).graph.order*((uniformGapGraph x).preprocess family).graph.deg)
      (((uniformGapGraph x).preprocess family).graph.order*((uniformGapGraph x).preprocess family).graph.deg)
      alphabet (alphabet*alphabet)
      (edgeCount ((uniformGapGraph x).preprocess family).graph.order ((uniformGapGraph x).preprocess family).graph.deg) :=
  game (V := ((uniformGapGraph x).preprocess family).graph.order)
    (D := ((uniformGapGraph x).preprocess family).graph.deg) (A := alphabet) (numberedData x) (Fintype.card_pos (α := DinurAlpha))

/-- Full exact source-specific result, with every atomic reader discharged. -/
theorem coverQuery_source_eq (x : List Bool) (t : Nat)
    (e : Fin ((edgeCount ((uniformGapGraph x).preprocess family).graph.order
      ((uniformGapGraph x).preprocess family).graph.deg)^t))
    (s : Finset (Fin (alphabet^t)))
    (c : Column ((((uniformGapGraph x).preprocess family).graph.order*
      ((uniformGapGraph x).preprocess family).graph.deg)^t)
      ((((uniformGapGraph x).preprocess family).graph.order*
      ((uniformGapGraph x).preprocess family).graph.deg)^t)
      (alphabet^t) ((alphabet*alphabet)^t)) :
    coverQuery t (publicQueryInput (V := ((uniformGapGraph x).preprocess family).graph.order) (D := ((uniformGapGraph x).preprocess family).graph.deg) (t := t) (sourceDegree x) e s c x)=
      if LocallySatisfiable (numberedData x) then
        incidence (repeated (sourceGame x) t) e s c
      else false := by
  have hc := coreQuery_public_eq (V := ((uniformGapGraph x).preprocess family).graph.order) (D := ((uniformGapGraph x).preprocess family).graph.deg) (t := t) (sourceDegree x) (numberedData x) e s c x
    (diagonalBit_flat_eq x) (endpointNum_flat_eq x)
  have hs : querySource (publicQueryInput (V := ((uniformGapGraph x).preprocess family).graph.order) (D := ((uniformGapGraph x).preprocess family).graph.deg) (t := t) (sourceDegree x) e s c x)=x := by
    simp only [publicQueryInput,querySource,pairSnd_pair,pairFst_pair]
  unfold coverQuery
  rw [hs,hc]
  by_cases h : globallyLocal x=true
  · simp only [h,Bool.true_and,ite_eq_left ((globallyLocal_eq x).mp h)]
    simp only [sourceGame]
  · have hf : globallyLocal x=false := Bool.eq_false_iff.mpr h
    have hn : ¬LocallySatisfiable (numberedData x) := fun hh => h ((globallyLocal_eq x).mpr hh)
    simp only [hf,Bool.false_and,ite_eq_right hn]



end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.coverQuery_source_eq
