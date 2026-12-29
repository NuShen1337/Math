import Theoretical.Inverse.Transfer.RankLiftUnit
import Theoretical.Inverse.Transfer.EvaluateRank

/-! # Lifting a simultaneous solution with negligible normalized ranks -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem unitary_rows {D : Tower} {X : I → D.Space} (hx : ∀ v, X v ∈ unitary D.Space)
    (L : J → Expr I) (he : ∀ j, ringValue (scalars D) X (L j) = 0) :
    ∃ T : ∀ i, Table I (D.ord i), (∀ i, Feasible .complex (T i)) ∧
      ∀ j, D.null (fun i => eval (T i) (L j)) := by
  choose U hu ht using fun v => unit_lift (hx v)
  refine ⟨fun i v => U v i,fun i v => ⟨ht v i,fun _ _ => trivial⟩,fun j => ?_⟩
  apply (reduce_zero _ _).mp
  rw [reduce_eval D U,funext hu,he]

end BoundaryDomains.RankRing
