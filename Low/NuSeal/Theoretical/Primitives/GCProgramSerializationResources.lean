import Theoretical.Primitives.GCProgramSerializationInput

/-! # Public polynomial resources of the exact GC serializer -/
set_option maxHeartbeats 4000000
namespace NuSeal.GCProgramSerialization
open NandArithmetic GarblingCircuit SourceProgramSerialization
open scoped BigOperators

/-- Exact public structural size, allowing computed versus supplied result bits. -/
def templateSize (data n a k firstGates circuitGates resultGates : Nat) : Nat :=
  3*data+14*n+62+a*(2*data+19*n+65+k*(4*data+27*n+101+3*firstGates))+
    circuitGates+2*resultGates

/-- No assignment of secret data occurs in this resource expression. -/
theorem ordinaryTemplate_size {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) :
    (programTemplate (ordinaryControls a r k) (dataSeed a r k) f c).size =
      templateSize (dataLength a r k) (a*(1+r)+2) a k f.val.gates c.val.val.gates 0 := by
  simp [programTemplate, packTemplate, imageTemplate, guardTemplate, equalTemplate,
    chooseTemplate, bitTemplate, constantBit, resultTemplate, Controls.selectedImage,
    ordinaryControls, Template.size, firstCircuit, tagCircuit, constant, templateSize]
  ring

theorem computedTemplate_size {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) :
    (programTemplate (computedControls (r := r) (k := k) c) (dataSeed a r k) f c).size =
      templateSize (dataLength a r k) (a*(1+r)+2) a k f.val.gates c.val.val.gates c.val.val.gates := by
  simp [programTemplate, packTemplate, imageTemplate, guardTemplate, equalTemplate,
    chooseTemplate, bitTemplate, constantBit, resultTemplate, Controls.selectedImage,
    computedControls, ordinaryControls, Template.size, firstCircuit, tagCircuit, constant, templateSize]
  ring

/-- Public branch capacities charge both possible skeletons, including every NOT. -/
def templateCapacity (a k firstGates circuitGates : Nat) : Nat :=
  a*k*(2*firstGates+23)+12*a+circuitGates+8

theorem ordinaryTemplate_capacity {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) :
    (programTemplate (ordinaryControls a r k) (dataSeed a r k) f c).capacity =
      templateCapacity a k f.val.gates c.val.val.gates := by
  simp [programTemplate, packTemplate, imageTemplate, guardTemplate, equalTemplate,
    chooseTemplate, bitTemplate, constantBit, resultTemplate, Template.capacity,
    firstCircuit, tagCircuit, constant, templateCapacity]
  ring

theorem computedTemplate_capacity {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) :
    (programTemplate (computedControls (r := r) (k := k) c) (dataSeed a r k) f c).capacity =
      templateCapacity a k f.val.gates c.val.val.gates := by
  simp [programTemplate, packTemplate, imageTemplate, guardTemplate, equalTemplate,
    chooseTemplate, bitTemplate, constantBit, resultTemplate, Template.capacity,
    firstCircuit, tagCircuit, constant, templateCapacity]
  ring

/-- A common public bound for both data-result and C_KE-computed serializers. -/
def serializationBound (a r k fg cg : Nat) : Nat :=
  generatorBound (a*(1+r)+2)
    (templateSize (dataLength a r k) (a*(1+r)+2) a k fg cg cg)
    (templateCapacity a k fg cg) (gateCapacity a k 2 fg cg)

attribute [local irreducible] generator programTemplate

theorem ordinaryGenerator_gates_le {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) :
    (generator (ordinaryControls a r k) (dataSeed a r k) f c).gates ≤
      serializationBound a r k fg cg := by
  apply (generator_gates_le _ _ _ _).trans
  rw [ordinaryTemplate_size, ordinaryTemplate_capacity]
  unfold serializationBound generatorBound templateSize templateCapacity
  gcongr
  all_goals first | exact f.property | exact c.val.property | exact Nat.zero_le _

theorem computedGenerator_gates_le {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (c : OptionCircuit a cg) :
    (generator (computedControls c) (dataSeed a r k) f c).gates ≤
      serializationBound a r k fg cg := by
  apply (generator_gates_le _ _ _ _).trans
  rw [computedTemplate_size, computedTemplate_capacity]
  unfold serializationBound generatorBound templateSize templateCapacity
  gcongr
  all_goals first | exact f.property | exact c.val.property

end NuSeal.GCProgramSerialization
