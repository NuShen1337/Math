import Theoretical.Inverse.KernelDecision.MatrixTest
import Theoretical.Inverse.KernelDecision.MatrixActions

/-! # Choosing a nonzero column and returning to a vector over the standard basis -/

noncomputable section
namespace BoundaryDomains.KernelDecision

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Effective Short Orbit FiniteTest
open scoped Matrix Matrix.Norms.L2Operator
variable {I V : Type} {d k j m l : ℕ}

theorem evaluate_system {c : Packet} {X : Table (Fin (vars c)) d}
    {U : Operators (Fin (vars c)) (Vec d)}
    (hx : ∀ v, X v ∈ unitary (Square d)) (he : ∀ v x, toEuclideanLin (X v) x = U v x)
    (x : Vec d) (i : Fin (rows c)) :
    toEuclideanLin (residual c X i) x = evaluate U x (system c i) := by
  simp only [residual,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    action_word hx he,evaluate,system,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

theorem vector_test (c : Packet) (hd : 0 < d) :
    ZeroExists (test c d) ↔
      ∃ (U : Operators (Fin (vars c)) (Vec d)) (x : Vec d), x ≠ 0 ∧
        ∀ i, evaluate U x (system c i) = 0 := by
  rw [matrix_test]
  constructor
  · rintro ⟨X,W,hw,hx,hh⟩
    choose U hu using fun v => realize_operator (hx v)
    have hcol : ∃ j : Fin d, W.col j ≠ 0 := by
      by_contra! hc
      exact hw (Matrix.ext fun i j => congrFun (hc j) i)
    obtain ⟨j,hj⟩ := hcol
    refine ⟨U,WithLp.toLp 2 (W.col j),fun h => hj (congrArg WithLp.ofLp h),?_⟩
    intro i
    rw [← evaluate_system hx hu]
    apply PiLp.ext
    intro r
    exact congrArg (fun A : Square d => A r j) (hh i)
  · rintro ⟨U,x,hx,h⟩
    choose X hu he using fun i => realize_unitary (U i)
    let W : Square d := Matrix.of fun i _ => x i
    refine ⟨X,W,?_,hu,?_⟩
    · intro hw
      exact hx (PiLp.ext fun i => congrArg (fun A : Square d => A i ⟨0,hd⟩) hw)
    · intro i
      have hz := (evaluate_system hu he x i).trans (h i)
      apply Matrix.ext
      intro r s
      exact congrArg (fun y : Vec d => y r) hz

theorem word_length (c : Packet) (i a t : ℕ) :
    (prefixWord c i a t).length ≤ t := by
  induction t with
  | zero => simp [prefixWord]
  | succ t ih =>
    unfold prefixWord
    dsimp
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

theorem degree_bound (c : Packet) (i : Fin (rows c)) :
    ∀ a ∈ system c i, a.2.length ≤ depth c := by
  intro a ha
  obtain ⟨b,rfl⟩ := List.mem_ofFn.mp ha
  exact word_length _ _ _ _

end BoundaryDomains.KernelDecision
