import Theoretical.Inverse.ImaginaryTrace.LossLimit
import Statement.Inverse.ImaginaryTrace.MomentList
import Theoretical.Inverse.Transfer.UniformResidual

/-! # Taking one sign preserves the full rational diagram in rank -/

noncomputable section
namespace BoundaryDomains.Moment

open Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {ι κ L : Type} {D : Tower} {ε : ℚ}

theorem oriented_rank_rows (j : ι) {X : ι → D.Space} (hx : ∀ a, X a ∈ unitary D.Space)
    (hs : X j * X j = -1) (hc : ∀ a, Commute (X j) (X a)) :
    ∃ (r : D.index → ℕ) (Y : ∀ i, Table ι (r i)),
      (∀ i, 0 < r i ∧ r i ≤ D.ord i ∧ D.ord i ≤ 2*r i) ∧
      (∀ i, Feasible .complex (Y i)) ∧ (∀ i, Y i j = Complex.I • (1 : Square (r i))) ∧
      ∀ f : Expr ι, ringValue (scalars D) X f = 0 →
        Tendsto (fun i => ((eval (Y i) f).rank:ℝ) / r i) (D.ω : Filter D.index) (𝓝 0) := by
  choose U hu hv using fun a => unit_lift (hx a)
  let T : ∀ i, Table ι (D.ord i) := fun i a => U a i
  have ht (i : D.index) : Feasible .complex (T i) := fun a => ⟨hv a i,fun _ _ => trivial⟩
  have hs' : D.null (U j * U j + 1) := by
    rw [← reduce_zero,map_add,map_mul,map_one,hu,hs,neg_add_cancel]
  have hc' (a : ι) : D.null (U j * U a - U a * U j) := by
    rw [← reduce_eq,map_mul,map_mul,hu,hu,(hc a).eq]
  obtain ⟨r,Y,hr,hy,hj,h⟩ := orientation_limit (T := T) (j := j) ht hs' hc'
  refine ⟨r,Y,hr,hy,hj,fun f hf => h f ?_⟩
  change D.null (fun i => eval (fun v => U v i) f)
  rw [← reduce_zero,reduce_eval,funext hu,hf]

theorem central_relations {R : Type} [Ring R] [StarRing R] (c : ℂ →+* R) {X : ι → R}
    (j : ι)
    (hs : ringValue c X (.add (.mul (.var j) (.var j)) (.const 1)) = 0)
    (hc : ∀ i, ringValue c X
      (Program.difference (.mul (.var j) (.var i)) (.mul (.var i) (.var j))) = 0) :
    X j * X j = -1 ∧ ∀ i, Commute (X j) (X i) := by
  rw [ringValue,ringValue,ringValue,ringValue,Rat.cast_one,map_one] at hs
  refine ⟨eq_neg_of_add_eq_zero_left hs,fun i => ?_⟩
  have he := hc i
  simp only [Program.difference,ringValue,Rat.cast_neg,Rat.cast_one,map_neg,map_one,neg_one_mul,
    ← sub_eq_add_neg,sub_eq_zero] at he
  exact he

end BoundaryDomains.Moment
