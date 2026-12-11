import Theoretical.Primitives.EncodedReceiverChallengeResources

/-! Every physical receiver site really executes, even when its value is replaced. -/
noncomputable section
namespace NuSeal.EncodedReceiverChallenge
open EncodedOracleDAG KernelExecutionCore FiniteRealLaw
open scoped BigOperators
variable {pubWidth length keyWidth : Nat} {ctxSig testSig : Signature}

private theorem exact_fanout {σ : Signature} (sem : Semantics σ) (price : σ.Op → Nat)
    {n k r : Nat} (p : Circuit σ n k) (q : Circuit σ n r) (x : Bits n)
    {cp cq : Nat} (hp : p.ExactCost price x cp) (hq : q.ExactCost price x cq) :
    (p.fanout q).ExactCost price x (cp+cq) := by
  apply (Circuit.valid_fanout sem price p q x _).mpr
  apply Program.Valid.mono price p.program x hp
  intro y c hc
  apply Program.Valid.mono price q.program x hq
  intro z d hd
  exact congrArg₂ (·+·) hc hd

private theorem exact_bundle {σ : Signature} (sem : Semantics σ) (price : σ.Op → Nat)
    {n count width : Nat} (cs : Fin count → Circuit σ n width) (x : Bits n)
    (cost : Fin count → Nat) (h : ∀ i, (cs i).ExactCost price x (cost i)) :
    (Circuit.bundleCount cs).ExactCost price x (∑ i, cost i) := by
  induction count with
  | zero => simp [Circuit.bundleCount,Circuit.ExactCost,Circuit.Valid,Circuit.select,Program.Valid]
  | succ count ih =>
      change ((cs 0).fanout (Circuit.bundleCount (fun i : Fin count => cs i.succ))).ExactCost
        price x (∑ i, cost i)
      rw [Fin.sum_univ_succ]
      exact exact_fanout sem price _ _ x (h 0)
        (ih _ (fun i => cost i.succ) (fun i => h i.succ))

private theorem exact_nand {σ : Signature} (sem : Semantics σ) (price : σ.Op → Nat)
    {n k : Nat} (c : NandArithmetic.Circuit n k) (x : Bits n) :
    (Circuit.ofNand c).ExactCost price x 0 := by
  apply (Circuit.valid_iff sem price _ x _).mpr
  intro path
  rw [Circuit.execute_ofNand_events]
  rfl

/-- Both witness branches still sample the genuine full first-message law. -/
theorem firstSlot_exactCost (price : (receiverSignature keyWidth).Op → Nat)
    (j i : Fin length) (x : Bits (workWidth pubWidth length keyWidth)) :
    (firstSlot pubWidth length keyWidth j i).ExactCost price x (price ()) := by
  simp [firstSlot,Circuit.ExactCost,Circuit.Valid,Program.Valid]

theorem freshKeys_exactCost (sem : Semantics (receiverSignature keyWidth))
    (price : (receiverSignature keyWidth).Op → Nat)
    (j : Fin length) (x : Bits (workWidth pubWidth length keyWidth)) :
    (freshKeys pubWidth length keyWidth j).ExactCost price x (length*price ()) := by
  simpa [freshKeys] using exact_bundle sem price (firstSlot pubWidth length keyWidth j) x
    (fun _ => price ()) (fun i => firstSlot_exactCost price j i x)

set_option backward.isDefEq.respectTransparency false in
/-- Exact primitive charges compose from actual context paths, not from a
resource certificate for the whole receiver wrapper. -/
theorem generate_exactCost
    (sem : Semantics (sumSignature ctxSig (receiverSignature keyWidth)))
    (price : (sumSignature ctxSig (receiverSignature keyWidth)).Op → Nat)
    (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (contextCost : Nat) (hC : C.ExactCost (price ∘ Sum.inl) Fin.elim0 contextCost)
    (challenge : Bits keyWidth) :
    (generate pubWidth length keyWidth C j).ExactCost price challenge
      (contextCost+length*price (.inr ())) := by
  have hc : (withContext pubWidth length keyWidth C).ExactCost price challenge contextCost := by
    rw [withContext,Circuit.exactCost_keepInput]
    unfold Circuit.ExactCost
    rw [Circuit.valid_relabel,Circuit.valid_inl]
    have he : challenge ∘ (Fin.elim0 : Fin 0 → Fin keyWidth) = Fin.elim0 := by
      funext i; exact Fin.elim0 i
    rw [he]
    exact hC
  have hf : ∀ x, ((freshKeys pubWidth length keyWidth j).inr ctxSig).keepInput.ExactCost
      price x (length*price (.inr ())) := by
    intro x
    rw [Circuit.exactCost_keepInput]
    unfold Circuit.ExactCost
    rw [Circuit.valid_inr]
    exact freshKeys_exactCost (rightSemantics sem) (price ∘ Sum.inr) j x
  have hp := Circuit.exactCost_comp price _ _ challenge _ _ hc hf
  unfold generate
  have hs := Circuit.exactCost_comp price _ _ challenge _ 0 hp
    (fun x => exact_nand sem price (selection pubWidth length keyWidth j) x)
  rw [Nat.add_zero] at hs
  exact hs

theorem circuit_exactCost
    (sem : Semantics (sumSignature (sumSignature ctxSig (receiverSignature keyWidth)) testSig))
    (price : (sumSignature (sumSignature ctxSig (receiverSignature keyWidth)) testSig).Op → Nat)
    (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (T : Circuit testSig (pubWidth+length*keyWidth) 1)
    (contextCost testCost : Nat)
    (hC : C.ExactCost (price ∘ Sum.inl ∘ Sum.inl) Fin.elim0 contextCost)
    (hT : ∀ x, T.ExactCost (price ∘ Sum.inr) x testCost)
    (challenge : Bits keyWidth) :
    (circuit pubWidth length keyWidth C j T).ExactCost price challenge
      ((contextCost+length*price (.inl (.inr ())))+testCost) := by
  unfold circuit
  apply Circuit.exactCost_comp price _ _ challenge _ _
  · unfold Circuit.ExactCost
    rw [Circuit.valid_inl]
    exact generate_exactCost (leftSemantics sem) (price ∘ Sum.inl) C j contextCost hC challenge
  · intro x
    unfold Circuit.ExactCost
    rw [Circuit.valid_inr]
    exact hT x

private theorem exact_zero {σ : Signature} (sem : Semantics σ) {n k : Nat}
    (C : Circuit σ n k) (x : Bits n) : C.ExactCost (fun _ => 0) x 0 := by
  apply (Circuit.valid_iff sem (fun _ => 0) C x _).mpr
  intro path
  simp [traceCost]

/-- This price observes receiver calls only; context and T labels are disjoint. -/
def receiverCallPrice : (sumSignature (sumSignature ctxSig (receiverSignature keyWidth)) testSig).Op → Nat
  | .inl (.inr _) => 1
  | _ => 0

/-- Exactly length real receiver events occur on every complete path. In the
one-witness branch j's freshly sampled value is discarded after the call. -/
theorem circuit_receiver_calls
    (sem : Semantics (sumSignature (sumSignature ctxSig (receiverSignature keyWidth)) testSig))
    (C : Circuit ctxSig 0 (pubWidth+length)) (j : Fin length)
    (T : Circuit testSig (pubWidth+length*keyWidth) 1) (challenge : Bits keyWidth)
    (path : ((circuit pubWidth length keyWidth C j T).execute sem challenge).Space) :
    traceCost (fun e : Event _ => receiverCallPrice e.1)
      (((circuit pubWidth length keyWidth C j T).execute sem challenge).events path) = length := by
  have h := circuit_exactCost sem receiverCallPrice C j T 0 0
    (exact_zero (leftSemantics (leftSemantics sem)) C Fin.elim0)
    (fun x => exact_zero (rightSemantics sem) T x) challenge
  have hs := Circuit.ExactCost.sound sem receiverCallPrice _ challenge _ h path
  simpa [receiverCallPrice] using hs

end NuSeal.EncodedReceiverChallenge
