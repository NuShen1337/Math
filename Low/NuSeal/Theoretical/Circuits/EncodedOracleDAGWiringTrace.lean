import Theoretical.Circuits.EncodedOracleDAGBundle
import Theoretical.Circuits.EncodedOracleDAGTrace

/-! # Exact pathwise resource assertions under actual circuit wiring -/
namespace NuSeal.EncodedOracleDAG
open KernelExecutionCore FiniteRealLaw
open scoped BigOperators

/-- Wire substitution changes no physical call and no accumulated cost. -/
theorem valid_rewireProgram {σ : Signature} {n w r : Nat} (price : σ.Op → Nat)
    (p : Program σ n w) (f : Fin n → Fin r) (x : Bits r) (post : Bits w → Nat → Prop) :
    (rewireProgram p f).program.Valid price x
      (fun a c => post (fun i => a ((rewireProgram p f).output i)) c) ↔
      p.Valid price (x ∘ f) post := by
  induction p with
  | inputs => rfl
  | const prev bit ih =>
    simpa only [rewireProgram,Program.Valid,appendBit_rewire] using
      ih (fun a c => post (appendBit a bit) c)
  | nand prev l r ih =>
    simpa only [rewireProgram,Program.Valid,appendBit_rewire,Function.comp_apply] using
      ih (fun a c => post (appendBit a (!(a l && a r))) c)
  | oracle prev op args enable ih =>
    simpa only [rewireProgram,Program.Valid,append_rewire,Function.comp_apply] using
      ih (fun a c => if a enable then ∀ b, post (Fin.append a b) (c+price op)
        else post (Fin.append a (fun _ => false)) c)

namespace Circuit
variable {σ : Signature} {n k r : Nat}

@[simp] theorem valid_relabel (price : σ.Op → Nat) (p : Circuit σ n k)
    (f : Fin n → Fin r) (x : Bits r) (post : Bits k → Nat → Prop) :
    (p.relabel f).Valid price x post ↔ p.Valid price (x ∘ f) post := by
  simpa only [Valid,relabel,Function.comp_apply] using
    valid_rewireProgram price p.program f x (fun a c => post (fun i => a (p.output i)) c)

/-- The second circuit receives the actual first output; costs add on that path. -/
theorem valid_comp (price : σ.Op → Nat) (p : Circuit σ n k) (q : Circuit σ k r)
    (x : Bits n) (post : Bits r → Nat → Prop) :
    (p.comp q).Valid price x post ↔ p.Valid price x
      (fun y c => q.Valid price y (fun z d => post z (c+d))) := by
  change (p.program.compose (q.relabel p.output).program).Valid price x
    (fun a c => post (fun i => a ((q.relabel p.output).output i)) c) ↔ _
  rw [Program.valid_compose]
  change p.program.Valid price x
    (fun a c => (q.relabel p.output).Valid price a (fun z d => post z (c+d))) ↔ _
  simp only [valid_relabel]
  rfl

@[simp] theorem valid_mapOutput (price : σ.Op → Nat) (p : Circuit σ n k)
    (f : Fin r → Fin k) (x : Bits n) (post : Bits r → Nat → Prop) :
    (p.mapOutput f).Valid price x post ↔ p.Valid price x (fun y c => post (y ∘ f) c) := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem valid_keepInput (sem : Semantics σ) (price : σ.Op → Nat)
    (p : Circuit σ n k) (x : Bits n) (post : Bits (n+k) → Nat → Prop) :
    p.keepInput.Valid price x post ↔ p.Valid price x (fun y c => post (Fin.append x y) c) := by
  rw [valid_iff sem,valid_iff sem]
  apply forall_congr'
  intro path
  rw [execute_keepInput_output]
  rfl

/-- Exact execution cost is preserved by output wiring and retained inputs. -/
@[simp] theorem exactCost_keepInput (price : σ.Op → Nat) (p : Circuit σ n k)
    (x : Bits n) (cost : Nat) :
    p.keepInput.ExactCost price x cost ↔ p.ExactCost price x cost := Iff.rfl
@[simp] theorem exactCost_mapOutput (price : σ.Op → Nat) (p : Circuit σ n k)
    (f : Fin r → Fin k) (x : Bits n) (cost : Nat) :
    (p.mapOutput f).ExactCost price x cost ↔ p.ExactCost price x cost := Iff.rfl

/-- No whole-wrapper cost field: the two actual syntax certificates compose. -/
theorem exactCost_comp (price : σ.Op → Nat) (p : Circuit σ n k) (q : Circuit σ k r)
    (x : Bits n) (a b : Nat) (hp : p.ExactCost price x a)
    (hq : ∀ y, q.ExactCost price y b) : (p.comp q).ExactCost price x (a+b) := by
  apply (valid_comp price p q x _).mpr
  apply Program.Valid.mono price p.program x hp
  intro y c hc
  apply Program.Valid.mono price q.program (fun i => y (p.output i)) (hq _)
  intro z d hd
  exact congrArg₂ (·+·) hc hd

theorem valid_fanout (sem : Semantics σ) (price : σ.Op → Nat)
    (p : Circuit σ n k) (q : Circuit σ n r) (x : Bits n)
    (post : Bits (k+r) → Nat → Prop) :
    (p.fanout q).Valid price x post ↔ p.Valid price x
      (fun y c => q.Valid price x (fun z d => post (Fin.append y z) (c+d))) := by
  simp only [fanout,valid_mapOutput,valid_comp,valid_keepInput sem]
  have hx (y : Bits k) : (Fin.append x y ∘ fun i : Fin n => i.castAdd k) = x := by
    funext i; simp only [Function.comp_apply,Fin.append_left]
  simp only [valid_relabel,hx]
  have hw (y : Bits k) (z : Bits r) :
      (Fin.append (Fin.append x y) z ∘
        Fin.append (fun i : Fin k => (i.natAdd n).castAdd r) (fun i : Fin r => i.natAdd (n+k))) =
      Fin.append y z := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  simp only [hw]

end Circuit
end NuSeal.EncodedOracleDAG
