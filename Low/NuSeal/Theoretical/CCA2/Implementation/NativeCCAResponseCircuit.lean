import Theoretical.CCA2.Implementation.NativeCCAResponseWiring

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! The actual ciphertext-only fixed-coordinate CPA response. The only
external bits are the original public description and one bit ciphertext.
All other randomness is a disjoint private fair tape of generated NAND code.
-/
namespace NuSeal.NativeCCA.ResponseCircuit
open EncodedOracleDAG ClassicalOracleBackend SamplingTwoStage

variable {p c ell t a s : Nat} (base : Primitive (p+1) c)
  (source0 : First base ell t (p+a) s) (source1 : Second base ell t (p+a) s)

def hybrid (j : Fin ell) : NandArithmetic.Circuit (ResponseWiring.rawWidth base source0 source1) (ell*c) :=
  (WordHybrid.circuit base j).relabel (ResponseWiring.hybridLabels base source0 source1)
def withWord (j : Fin ell) : NandArithmetic.Circuit (ResponseWiring.rawWidth base source0 source1)
    (ResponseWiring.workWidth base source0 source1) := (NandArithmetic.Circuit.select id).fanout (hybrid base source0 source1 j)
def withResult : NandArithmetic.Circuit (ResponseWiring.workWidth base source0 source1) (ResponseWiring.workWidth base source0 source1+1) :=
  (NandArithmetic.Circuit.select id).fanout
    ((QueryController.circuit base source0 source1).relabel (ResponseWiring.controllerLabels base source0 source1))
def circuit (j : Fin ell) : NandArithmetic.Circuit (ResponseWiring.rawWidth base source0 source1) 1 :=
  (withWord base source0 source1 j).comp ((withResult base source0 source1).comp
    (OrientationCircuit.circuit.relabel (ResponseWiring.orientationLabels base source0 source1 j)))

def primitive (j : Fin ell) : Primitive (p+c) 1 := ⟨ResponseWiring.coins base source0 source1,circuit base source0 source1 j⟩

theorem hybrid_eval (j : Fin ell) (pub : Bits p) (challenge : Bits c) (left right : Bits ell) (ctx : Bits a)
    (header : Bits (ResponseHeader.width t)) (tapes : Fin ell → Bits base.coins)
    (control : Bits (ResponseWiring.controllerCoins base source0 source1)) (fair : Bits 1) :
    (hybrid base source0 source1 j).eval
      (ResponseWiring.raw base source0 source1 pub challenge left right ctx header (Circuit.flattenBundle tapes) control fair) =
      Circuit.flattenBundle (WordHybrid.fake base pub j left right challenge tapes) := by
  rw [hybrid,NandArithmetic.Circuit.eval_relabel,ResponseWiring.hybridLabels_eval]
  exact WordHybrid.primitive_run base pub j left right challenge tapes

theorem primitive_run (j : Fin ell) (pub : Bits p) (challenge : Bits c) (left right : Bits ell) (ctx : Bits a)
    (header : ResponseHeader.Header t) (tapes : Fin ell → Bits base.coins)
    (control : Bits (ResponseWiring.controllerCoins base source0 source1)) (fair : Bits 1) :
    (primitive base source0 source1 j).run (Fin.append pub challenge)
      (ResponseWiring.pack base source0 source1 left right ctx (ResponseHeader.encode header) (Circuit.flattenBundle tapes) control fair) =
      fun _ : Fin 1 => OrientedSampler.Experiment.orient (left j) (right j)
        ((QueryController.primitive base source0 source1).run
          (QueryController.input base left pub (Fin.append pub ctx)
            (ConcreteCollector.packet (WordHybrid.fake base pub j left right challenge tapes) header)) control 0) (fair 0) := by
  let raw := ResponseWiring.raw base source0 source1 pub challenge left right ctx (ResponseHeader.encode header)
    (Circuit.flattenBundle tapes) control fair
  let word := WordHybrid.fake base pub j left right challenge tapes
  have hw : (withWord base source0 source1 j).eval raw = Fin.append raw (Circuit.flattenBundle word) := by
    rw [withWord,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_select,hybrid_eval]
    rfl
  have hc : ((QueryController.circuit base source0 source1).relabel (ResponseWiring.controllerLabels base source0 source1)).eval
      (Fin.append raw (Circuit.flattenBundle word)) =
      (QueryController.primitive base source0 source1).run
        (QueryController.input base left pub (Fin.append pub ctx) (ConcreteCollector.packet word header)) control := by
    rw [NandArithmetic.Circuit.eval_relabel,ResponseWiring.controllerLabels_eval]
    rfl
  change (circuit base source0 source1 j).eval raw = _
  rw [circuit,NandArithmetic.Circuit.eval_comp,hw,NandArithmetic.Circuit.eval_comp,
    withResult,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_select,hc]
  simp only [Function.comp_id]
  rw [NandArithmetic.Circuit.eval_relabel,ResponseWiring.orientationLabels_eval,OrientationCircuit.eval]

theorem gates (j : Fin ell) : (primitive base source0 source1 j).circuit.gates =
    ell*base.circuit.gates+(QueryController.primitive base source0 source1).circuit.gates+16 := by
  have h := WordHybrid.gates base j
  change (WordHybrid.circuit base j).gates = _ at h
  simp only [primitive,circuit,withWord,withResult,hybrid,NandArithmetic.Circuit.gates_comp,
    NandArithmetic.Circuit.gates_fanout,NandArithmetic.Circuit.gates_select,NandArithmetic.Circuit.gates_relabel,
    h,OrientationCircuit.gates,Nat.zero_add]
  rfl

end NuSeal.NativeCCA.ResponseCircuit
