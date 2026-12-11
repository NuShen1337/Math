import Theoretical.Source.EncodedCoverLocal
import Theoretical.Source.EncodedCoverQuery

/-! Atomic semantic facts for arbitrary flat dart indices of the actual source.
No relation or endpoint correspondence is assumed. The numbered regular-CSP
adapter and the globally fixed graph readers prove both correspondences. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 400000
noncomputable section
namespace NuSeal.Exploration.EncodedCover
open Complexity SupportRegCSPBridge RegularConstraintGame

section GenericNumbering
variable {α : Type} (R : RegCSP α)
    [NumEnc R.graph.V] [NumEnc R.graph.D]

/-- Unpacking a flat numbered dart gives the canonical vertex and local dart. -/
theorem unpack_dartEquiv (v : R.graph.V) (d : R.graph.D) :
    finProdFinEquiv.symm (RegCSPNumberedAdapter.dartEquiv R (v,d)) =
      (RegCSPNumberedAdapter.vertexEquiv R v, RegCSPNumberedAdapter.degreeEquiv R d) := by
  simp only [RegCSPNumberedAdapter.dartEquiv, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.symm_apply_apply]
  rfl

@[simp] theorem unpack_dartEquiv_vertex_val (v : R.graph.V) (d : R.graph.D) :
    (finProdFinEquiv.symm (RegCSPNumberedAdapter.dartEquiv R (v,d))).1.val = NumEnc.enc v := by
  rw [unpack_dartEquiv, RegCSPNumberedAdapter.vertexEquiv_val]

@[simp] theorem unpack_dartEquiv_dart_val (v : R.graph.V) (d : R.graph.D) :
    (finProdFinEquiv.symm (RegCSPNumberedAdapter.dartEquiv R (v,d))).2.val = NumEnc.enc d := by
  rw [unpack_dartEquiv, RegCSPNumberedAdapter.degreeEquiv_val]

end GenericNumbering

variable [NumEnc DinurAlpha]

/-- Actual encoded local relation, at every flat source dart. -/
theorem diagonalBit_flat_eq (x : List Bool)
    (p : Fin ((sourceReg x).graph.order*(sourceReg x).graph.deg)) (a b : Fin alphabet) :
    diagonalBit x (finProdFinEquiv.symm p).1.val (finProdFinEquiv.symm p).2.val a b =
      (numberedData x).constraint p a b := by
  obtain ⟨⟨v,d⟩,rfl⟩ := (RegCSPNumberedAdapter.dartEquiv (sourceReg x)).surjective p
  rw [unpack_dartEquiv_vertex_val, unpack_dartEquiv_dart_val]
  exact diagonalBit_eq x v d a b

/-- Actual encoded endpoint, at every flat source dart and either endpoint side. -/
theorem endpointNum_flat_eq (x : List Bool)
    (p : Fin ((sourceReg x).graph.order*(sourceReg x).graph.deg)) (side : Fin 2) :
    endpointNum side x (finProdFinEquiv.symm p).1.val (finProdFinEquiv.symm p).2.val =
      (endpoint (numberedData x) p side).val := by
  obtain ⟨⟨v,d⟩,rfl⟩ := (RegCSPNumberedAdapter.dartEquiv (sourceReg x)).surjective p
  rw [unpack_dartEquiv_vertex_val, unpack_dartEquiv_dart_val]
  have hn : neighborNum x (NumEnc.enc v) (NumEnc.enc d) =
      NumEnc.enc ((sourceReg x).graph.nbr v d) := neighborNum_eq x v d
  by_cases hs : side=0
  · simp only [endpointNum, endpoint, hs, ite_true,
      RegCSPNumberedAdapter.vertex_encode, RegCSPNumberedAdapter.vertexEquiv_val]
  · simp only [endpointNum, endpoint, hs, ite_false, numberedData,
      RegularEndpointGame.diagonalized_neighbor, RegCSPNumberedAdapter.neighbor_encode,
      RegCSPNumberedAdapter.vertexEquiv_val]
    exact hn

omit [NumEnc DinurAlpha] in
/-- The same unpacking provides the exact public flat-index arithmetic. -/
theorem flat_dart_index (x : List Bool)
    (p : Fin ((sourceReg x).graph.order*(sourceReg x).graph.deg)) :
    (finProdFinEquiv.symm p).1.val*(sourceReg x).graph.deg +
      (finProdFinEquiv.symm p).2.val = p.val := by
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply p)
  change (finProdFinEquiv.symm p).2.val +
    (sourceReg x).graph.deg*(finProdFinEquiv.symm p).1.val = p.val at h
  simpa only [Nat.add_comm, Nat.mul_comm] using h

end NuSeal.Exploration.EncodedCover
#print axioms NuSeal.Exploration.EncodedCover.diagonalBit_flat_eq
#print axioms NuSeal.Exploration.EncodedCover.endpointNum_flat_eq
