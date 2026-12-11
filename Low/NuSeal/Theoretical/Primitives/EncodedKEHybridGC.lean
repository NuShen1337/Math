import Theoretical.Primitives.EncodedKEHybridPostprocess

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! One online gcIO call and the complete selected-view sender postprocessor.
The IO challenge wrapper starts at the supplied code, with literal labels. -/
namespace NuSeal.EncodedKEHybrid
open EncodedOracleDAG FiniteRealLaw EncodedKEEncryption

def gcViewCircuit (Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat) :
    Circuit (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth)
      (descriptorWidth+(Lw+known)*(1+r)) (viewWidth Lw known r codeWidth) :=
  ((advice (descriptorWidth+(Lw+known)*(1+r)) (fun _ : Fin 1 => true)).fanout
    (Circuit.select id)).comp
      ((callRetain (σ := signature freshWidth descriptorWidth keyWidth codeWidth responseWidth) .gcIO
        (fun i => (i.castAdd ((Lw+known)*(1+r))).natAdd 1) ⟨0,by omega⟩).mapOutput
        (Fin.append (fun i : Fin codeWidth => i.natAdd (1+(descriptorWidth+(Lw+known)*(1+r))))
          (fun i : Fin ((Lw+known)*(1+r)) => ((i.natAdd descriptorWidth).natAdd 1).castAdd codeWidth)))

theorem gcViewCircuit_exact {Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits descriptorWidth → FiniteRealLaw (Bits codeWidth))
    (descriptor : Bits descriptorWidth) (labels : Garbling.Labels (Lw+known) (Bits r)) :
    (gcViewCircuit Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth).eval
      (primitiveSemantics outer gcIO) (Fin.append descriptor (encodeKnownLabels labels)) =
      (gcIO descriptor).map (fun code => encodeView (Lw := Lw) (known := known) (code,labels)) := by
  simp only [gcViewCircuit,Circuit.eval_comp,Circuit.eval_fanout,advice_eval,Circuit.eval_select,
    law_map_pure,FiniteRealLaw.pure_bind,Circuit.eval_mapOutput,callRetain_eval]
  simp only [Function.comp_def,id_eq,Fin.append_right,Fin.append_left]
  have hen : Fin.append (fun _ : Fin 1 => true)
      (Fin.append descriptor (encodeKnownLabels labels)) ⟨0,by omega⟩ = true := by
    simp [Fin.append,Fin.addCases]
  simp only [hen,slotLaw,↓reduceIte,primitiveSemantics]
  apply eq_of_expect_eq
  intro test
  simp only [expect_map]
  apply expect_congr
  intro code
  apply congrArg test
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [encodeView]
  · simp only [Fin.append_right,encodeView]
    exact (Fin.append_left _ code ((j.natAdd descriptorWidth).natAdd 1)).trans
      ((Fin.append_right (fun _ : Fin 1 => true) _ (j.natAdd descriptorWidth)).trans
        (Fin.append_right descriptor (encodeKnownLabels labels) j))

def gcPostprocessCircuit {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) :
    Circuit (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth)
      (descriptorWidth+(Lw+known)*(1+r)) (ciphertextLength Lw known r codeWidth responseWidth) :=
  (gcViewCircuit Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth).comp
    (postprocessCircuit freshWidth descriptorWidth keys selector)

theorem gcPostprocessCircuit_exact {Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits descriptorWidth → FiniteRealLaw (Bits codeWidth))
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (descriptor : Bits descriptorWidth) (labels : Garbling.Labels (Lw+known) (Bits r)) :
    (gcPostprocessCircuit freshWidth descriptorWidth keys selector).eval
      (primitiveSemantics outer gcIO) (Fin.append descriptor (encodeKnownLabels labels)) =
      ((gcIO descriptor).bind (fun code => KE.postprocess outer keys selector (code,labels))).map
        encodeCiphertext := by
  rw [gcPostprocessCircuit,Circuit.eval_comp,gcViewCircuit_exact,FiniteRealLaw.bind_map]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind,expect_map]
  apply expect_congr
  intro code
  rw [postprocessCircuit_exact,expect_map]

def ioCipherCircuit {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (labels : Garbling.Labels (Lw+known) (Bits r)) :
    Circuit (signature freshWidth descriptorWidth keyWidth codeWidth responseWidth)
      codeWidth (ciphertextLength Lw known r codeWidth responseWidth) :=
  ((Circuit.select id).fanout (advice codeWidth (encodeKnownLabels labels))).comp
    (postprocessCircuit freshWidth descriptorWidth keys selector)

theorem ioCipherCircuit_exact {Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits descriptorWidth → FiniteRealLaw (Bits codeWidth))
    (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw)
    (labels : Garbling.Labels (Lw+known) (Bits r)) (code : Bits codeWidth) :
    (ioCipherCircuit freshWidth descriptorWidth keys selector labels).eval
      (primitiveSemantics outer gcIO) code =
      (KE.postprocess outer keys selector (code,labels)).map encodeCiphertext := by
  simp only [ioCipherCircuit,Circuit.eval_comp,Circuit.eval_fanout,Circuit.eval_select,
    advice_eval,law_map_pure,FiniteRealLaw.pure_bind,Function.comp_id]
  exact postprocessCircuit_exact freshWidth descriptorWidth outer gcIO keys selector (code,labels)

@[simp] theorem gcViewCircuit_constants (Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat) :
    (gcViewCircuit Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth).program.constants = 1 := by
  simp [gcViewCircuit,Circuit.mapOutput,Circuit.select,Program.constants]
@[simp] theorem gcViewCircuit_gates (Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat) :
    (gcViewCircuit Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth).program.gates = 0 := by
  simp [gcViewCircuit,Circuit.mapOutput,Circuit.select,Program.gates]
@[simp] theorem gcViewCircuit_calls (Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat) :
    (gcViewCircuit Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth).program.calls = 1 := by
  simp [gcViewCircuit,Circuit.mapOutput,Circuit.select,Program.calls]
@[simp] theorem gcViewCircuit_oracleCost (Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth : Nat)
    (price : Primitive → Nat) :
    (gcViewCircuit Lw known r freshWidth descriptorWidth keyWidth codeWidth responseWidth).program.oracleCost price = price .gcIO := by
  simp [gcViewCircuit,Circuit.mapOutput,Circuit.select,Program.oracleCost]

@[simp] theorem gcPostprocessCircuit_constants {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) :
    (gcPostprocessCircuit (known := known) (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth)
      freshWidth descriptorWidth keys selector).program.constants = 1+postAdviceWidth Lw keyWidth := by
  simp [gcPostprocessCircuit]
@[simp] theorem gcPostprocessCircuit_gates {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) :
    (gcPostprocessCircuit (known := known) (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth)
      freshWidth descriptorWidth keys selector).program.gates = 0 := by simp [gcPostprocessCircuit]
@[simp] theorem gcPostprocessCircuit_calls {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) :
    (gcPostprocessCircuit (known := known) (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth)
      freshWidth descriptorWidth keys selector).program.calls = 1+Lw*KE.labelBits r := by simp [gcPostprocessCircuit]
@[simp] theorem gcPostprocessCircuit_oracleCost {Lw known r keyWidth codeWidth responseWidth : Nat}
    (freshWidth descriptorWidth : Nat) (keys : Fin Lw → Bits keyWidth) (selector : Bits Lw) (price : Primitive → Nat) :
    (gcPostprocessCircuit (known := known) (r := r) (codeWidth := codeWidth) (responseWidth := responseWidth)
      freshWidth descriptorWidth keys selector).program.oracleCost price = price .gcIO+(Lw*KE.labelBits r)*price .sender := by
  simp [gcPostprocessCircuit]

end NuSeal.EncodedKEHybrid
