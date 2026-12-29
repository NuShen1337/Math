import Theoretical.Inverse.KernelDecision.SystemCoding

/-! # Unequal list lengths and zero equations cause no restriction on the input -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem padded_get {B : Type} (xs : List B) (h : xs.length = m) :
    ∃ f : Fin m → B, List.ofFn f = xs := by
  subst m
  exact ⟨xs.get,List.ofFn_get _⟩

theorem rational_inputs (p : Fin j → List (ℚ × Wrd (Fin k)))
    (hp : ∀ i, ∀ t ∈ p i, t.2.length ≤ l) :
    ∃ m z : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (U : Operators (Fin k) E) (x : E) (i : Fin j),
        evaluate U x (system (k,l,j,m,z) i) =
          evaluate U x ((p i).map fun t => ((t.1:ℂ),t.2)) := by
  let m := ∑ i, (p i).length
  let Z : ℚ × Wrd (Fin k) := (0,[])
  let P := fun i => p i ++ List.replicate (m-(p i).length) Z
  have hlen (i) : (P i).length = m := by
    have h : (p i).length ≤ m := single_le_sum (f:=fun b => (p b).length)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp only [P,List.length_append,List.length_replicate]
    omega
  choose f hf using fun i => padded_get (P i) (hlen i)
  have hl (i : Fin j) (a : Fin m) : (f i a).2.length ≤ l := by
    have ha : f i a ∈ P i := by rw [← hf]; exact List.mem_ofFn.mpr ⟨a,rfl⟩
    rcases List.mem_append.mp ha with h|h
    · exact hp i _ h
    · rw [(List.mem_replicate.mp h).2]
      exact Nat.zero_le _
  obtain ⟨z,hz⟩ := encode_system l (fun i a => (f i a).1) (fun i a => (f i a).2) hl
  refine ⟨m,z,?_⟩
  intro E _ _ U x i
  have hm : system (k,l,j,m,z) i = (P i).map fun t => ((t.1:ℂ),t.2) := by
    rw [hz,← hf,List.map_ofFn]
    rfl
  rw [hm]
  simp [evaluate,P,Z]

end BoundaryDomains.KernelDecision
