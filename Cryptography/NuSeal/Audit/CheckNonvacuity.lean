import Solution

/-! Small witnesses for the definitions shared by the theorem statements. -/
open NuSeal NuSeal.BatchCCA

namespace Audit

private def identityMatrix (n : Nat) (j i : Fin n) : ℤ := if j = i then 1 else 0
private theorem binary_id (n : Nat) : BinaryMatrix (identityMatrix n) := by
  intro j i; by_cases h : j = i <;> simp [identityMatrix,h]

/-- For the same family index and modulus one reduced target is supported and the other
is excluded. In the NO example all 33 rows are coverable, but every cover needs 33 sets. -/
private theorem support_cases (q : Nat) (modulus : 65536*(2^7)^2 ≤ q) :
    let B := ceilRoot (64 * scalarWidth 7)
    let F := (3*B-1)/(4*ceilRoot 1)+1
    ExactYes (identityMatrix 1) 1 ∧ Supported (scalarWidth 7-2) q B F (identityMatrix 1) ∧
    (∀ j : Fin 33, ∃ i ∈ (Finset.univ : Finset (Fin 33)), identityMatrix 33 j i = 1) ∧
    GapNo (identityMatrix 33) 1 ∧ ¬ Supported (scalarWidth 7-66) q B F (identityMatrix 33) := by
  have yes : ExactYes (identityMatrix 1) 1 := by
    refine ⟨fun _ => 1, by simp, ?_, ?_⟩ <;> simp [rowEval,identityMatrix,coeffNormSq]
  have no : GapNo (identityMatrix 33) 1 := by
    intro cover meets
    have allSets : cover = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j; obtain ⟨i, hi, entry⟩ := meets j
      have same : j = i := by simpa [identityMatrix] using entry
      exact same ▸ hi
    simp [allSets]
  refine ⟨yes, ?_, fun j => ⟨j, Finset.mem_univ _, by simp [identityMatrix]⟩, no, ?_⟩
  · exact (Solution.scalar_family_gap (h := 7) (K := 1) _ (by decide) (by decide)
      (by decide) (by decide) modulus (binary_id 1)).1 yes
  · exact (Solution.scalar_family_gap (h := 7) (K := 1) _ (by decide) (by decide)
      (by decide) (by decide) modulus (binary_id 33)).2 no

example : Supported 4264 1073741827 523 393 (identityMatrix 1) ∧
    ¬ Supported 4200 1073741827 523 393 (identityMatrix 33) := by
  have h := support_cases 1073741827 (by decide)
  have b : ceilRoot (64 * scalarWidth 7) = 523 := by
    change Nat.sqrt 273023 + 1 = 523
    have lo : 522 ≤ Nat.sqrt 273023 := Nat.le_sqrt.mpr (by decide)
    have hi : Nat.sqrt 273023 < 523 := Nat.sqrt_lt.mpr (by decide)
    omega
  have f : (3*523-1)/(4*ceilRoot 1)+1 = 393 := by decide
  simpa only [b, f, show scalarWidth 7 - 2 = 4264 by decide,
    show scalarWidth 7 - 66 = 4200 by decide, Nat.cast_ofNat] using And.intro h.2.1 h.2.2.2.2

/-- One-bit transparent test core. A challenge names its row. Reading that row's
pad and XORing it with the masked word always returns the input bit in this fixture. -/
private abbrev W := Word 1
private def enc : Unit → CoreEnc Unit W 1 := fun _ s _ => s
private def dec : Unit → CoreDec W 1 := fun _ c => some c
private def keys : Unit → Unit × Unit := fun _ => ((),())
private def roundtrip : Unit → Unit → Game Unit W 1 1 false 1 0 := fun _ _ =>
  .challenge 0 1 fun c => .ask c.core .pad fun reply =>
    match reply with
    | .inr (.inr pad) => .done (c.masked ^^^ pad == 1)
    | _ => .done false

example (s : W) : (mean fun t : Unit => indicator (decide (dec () (enc () s t) ≠ some s))) = 0 := by
  simp [dec,enc,indicator]

example : realWin keys enc dec roundtrip = 1 := by
  have point (β : Bool) (s : W) (u : BaseTab Unit 1 1) (t : TagTab 1 1) :
      realRun (enc ()) (dec ()) u t s β (roundtrip () ()) none = β := by
    cases β <;> simp [roundtrip,realRun,honest,sealPacket,enc,answer,pick,BitVec.xor_assoc]
  simp only [realWin,keys,point,beq_self_eq_true,indicator,ite_true,mean_const]

example : cpaBranch (fun _ : Unit => ()) enc roundtrip false = 1 ∧
    cpaBranch (fun _ : Unit => ()) enc roundtrip true = 1/2 := by
  have run (c s : W) : ev (hit s) (sim (enc ()) c (roundtrip () ()) [] [] none) =
      indicator (decide (s = c)) := by
    simp [roundtrip,sim,headerPacket,lookup,simAnswer,ev,hit]
  constructor
  · simp [cpaBranch,enc,pick,run,indicator]
  · simp only [cpaBranch,pick,ite_true,enc,run,mean_const]
    have one (s : W) : (mean fun t : W => indicator (decide (s=t))) = 1/2 := by
      calc
        _ = mean fun t : W => indicator (decide (t=s)) := mean_congr fun t => by
          by_cases h : s = t
          · simp [h]
          · simp [h, Ne.symm h]
        _ = _ := by simpa using mean_eq_bit s
    simp only [one,mean_const]

/-- Pre-challenge decryption succeeds, exact replay is refused, and a different
honest packet with the same core is allowed. An incorrect tag fails. -/
example :
    let u : BaseTab Unit 1 1 := fun _ => ((),0,0)
    let t : TagTab 1 1 := Prod.snd
    let p := honest (enc ()) u t 0 0
    let p' := honest (enc ()) u t 0 1
    p ≠ p' ∧ p.core = p'.core ∧ actualOpen (enc ()) (dec ()) u t none p = some 0 ∧
    actualOpen (enc ()) (dec ()) u t (some p) p = none ∧
    actualOpen (enc ()) (dec ()) u t (some p) p' = some 1 ∧
    actualOpen (enc ()) (dec ()) u t (some p) {p' with auth := 0} = none := by decide

end Audit
