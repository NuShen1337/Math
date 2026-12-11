import Theoretical.Transfer.Classical.EncodedClassicalOriginalConditionalData

/-! Equality transport of actual primitive comparisons into the original
recovery record. This is only a shape adapter: it derives no security or
functional correctness. In particular, the source evaluator remains the same
graph, and source correctness must be supplied for that graph and program. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedClassicalOriginalNativeTransport
open EncodedOracleDAG FiniteRealLaw WrapperResources UniversalNand
open EncodedOriginalPrimitiveAdmissions EncodedClassicalOriginalAdmission EncodedOriginalQuantumPrograms

/-- The exact pointwise primitive properties before changing the public shape
indices. Source functionality is kept separate from all six security bounds. -/
structure BeforeTransport
    {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity imageResponseWidth : Nat}
    (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity)
    {ImageST : Type*} [Fintype ImageST] [Nonempty ImageST]
    (imageOT : CircuitOT r k fg ImageST (Bits imageResponseWidth)) (bound : Monomial)
    (outerSender outerReceiver imageSender imageReceiver gcGap sourceGap : ℝ) : Prop where
  outerSender : (data.programs.outer.toOT data.correct).SenderKernelBound
    (AllowedTest bound N responseWidth) outerSender
  outerReceiver : KernelComparison (AllowedTest bound N keyWidth) outerReceiver
    ((uniform (Bits outerRT)).map ((data.programs.outer.toOT data.correct).first false))
    ((uniform (Bits outerRT)).map ((data.programs.outer.toOT data.correct).first true))
  imageSender : imageOT.toOT.SenderBound
    (fun test => AllowedTest bound N imageResponseWidth (fun response => pure (test response))) imageSender
  imageReceiver : KernelComparison (AllowedTest bound N k) imageReceiver
    ((uniform (Bits r)).map (imageOT.toOT.first false))
    ((uniform (Bits r)).map (imageOT.toOT.first true))
  gcIO : GarblingCircuit.NandIOBound
    (fun C : ConcreteKEExtraction.GCExecutable data.graph N (payloadWidth data.graph N) r k fg =>
      data.programs.gcIO.law (GarblingCircuit.description C))
    (AllowedTest bound N codeWidth) gcGap
  sourceIO : SourceIOBound (SourcePaddingCircuit.run (ell := a) (gates := capacity))
    SourcePaddingCircuit.size
    (fun c : Code (a+2) capacity => data.source.law c.serialize.bits)
    (AllowedTest bound N s) sourceGap
  sourceCorrect : SourceIOCorrect (SourcePaddingCircuit.run (ell := a) (gates := capacity))
    (fun c : Code (a+2) capacity => data.source.law c.serialize.bits)
    (CompiledSourceRecovery.execute data.graph)

/-- The transport preserves the complete data record and every full law.
It does not replace a source evaluator with an arbitrary interpreter. -/
theorem toOriginal_security
    {s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity imageResponseWidth : Nat}
    (data : ReceiverInstance s m N r k fg outerRT outerST keyWidth codeWidth responseWidth dWidth a capacity)
    (hN : 16≤N) (ha : a=SourcePaddingCircuit.originalLength N hN)
    (hc : capacity=SourcePaddingCircuit.originalCapacity N hN)
    {ImageST : Type*} [Fintype ImageST] [Nonempty ImageST]
    (imageOT : CircuitOT r k fg ImageST (Bits imageResponseWidth)) (bound : Monomial)
    (outerSender outerReceiver imageSender imageReceiver gcGap sourceGap : ℝ)
    (h : BeforeTransport data imageOT bound outerSender outerReceiver imageSender imageReceiver gcGap sourceGap) :
    EncodedClassicalOriginalConditionalMain.PrimitiveSecurity hN (data.toOriginal hN ha hc) imageOT bound
      outerSender outerReceiver imageSender imageReceiver gcGap sourceGap := by
  subst a
  subst capacity
  exact ⟨h.outerSender,h.outerReceiver,h.imageSender,fun _ => h.imageReceiver,
    h.gcIO,h.sourceIO,h.sourceCorrect⟩

end NuSeal.EncodedClassicalOriginalNativeTransport

#print axioms NuSeal.EncodedClassicalOriginalNativeTransport.BeforeTransport
#print axioms NuSeal.EncodedClassicalOriginalNativeTransport.toOriginal_security
