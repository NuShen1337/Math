import Theoretical.CCA2.Games.NativeCCAWordHybrid
import Theoretical.CCA2.Games.NativeCCAListHybrid

set_option backward.isDefEq.respectTransparency false

/-! Exact native orientation: equal endpoint bits select a fresh fair bit;
reversed endpoints complement membership, and forward endpoints preserve it.
-/
namespace NuSeal.NativeCCA.OrientationCircuit
open NandArithmetic

def xorEndpoint : Circuit 4 1 := Circuit.xor.relabel ![0,1]
def xorDecoded : Circuit 4 1 := Circuit.xor.relabel ![0,2]
def circuit : Circuit 4 1 :=
  ((xorEndpoint.fanout xorDecoded).fanout (Circuit.select (fun _ : Fin 1 => (3 : Fin 4)))).comp Circuit.mux

theorem eval (left right decoded fair : Bool) :
    circuit.eval ![left,right,decoded,fair] = fun _ : Fin 1 => OrientedSampler.Experiment.orient left right decoded fair := by
  have h0 : xorEndpoint.eval ![left,right,decoded,fair] = fun _ : Fin 1 => left ^^ right := by
    funext i
    simp only [xorEndpoint,Circuit.eval_relabel,Circuit.eval_xor,Function.comp_apply]
    rfl
  have h1 : xorDecoded.eval ![left,right,decoded,fair] = fun _ : Fin 1 => left ^^ decoded := by
    funext i
    simp only [xorDecoded,Circuit.eval_relabel,Circuit.eval_xor,Function.comp_apply]
    rfl
  rw [circuit,Circuit.eval_comp,Circuit.eval_fanout,Circuit.eval_fanout,h0,h1,Circuit.eval_select]
  have h2 : Fin.append (Fin.append (fun _ : Fin 1 => left ^^ right) (fun _ : Fin 1 => left ^^ decoded))
      (![left,right,decoded,fair] ∘ fun _ : Fin 1 => 3) = ![left ^^ right,left ^^ decoded,fair] := by
    funext i
    fin_cases i <;> rfl
  rw [h2]
  funext i
  rw [Circuit.eval_mux]
  cases left <;> cases right <;> cases decoded <;> cases fair <;> rfl

theorem gates : circuit.gates = 16 := by simp [circuit,xorEndpoint,xorDecoded]

end NuSeal.NativeCCA.OrientationCircuit
