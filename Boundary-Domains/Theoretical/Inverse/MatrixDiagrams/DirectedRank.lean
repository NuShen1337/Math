import Theoretical.Inverse.MatrixDiagrams.TailTower
import Theoretical.Inverse.MatrixDiagrams.SmallPart
import Theoretical.Inverse.Transfer.RankLiftUnit

/-! # Realizing all relations, including infinitely many, in one rank quotient -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem reduce_unitary {D : Tower} {A : D.Rows} (h : A ∈ unitary D.Rows) :
    D.reduce A ∈ unitary D.Space := by
  exact unitary_map D.reduce (fun Z => (reduce_star D Z).symm) h

theorem full_diagram [Nonempty I] (h : ModelsTransfer) (L : J → Expr I)
    (hm : ∀ s : Finset J, Nonempty (HSModel .complex (fun j : ↥s => L j.val))) :
    ∃ (D : Tower) (X : I → D.Space), (∀ v, X v ∈ unitary D.Space) ∧
      ∀ j, ringValue (scalars D) X (L j) = 0 := by
  choose d hd T ht he using finite_part h L hm
  let w : Ultrafilter (Finset J × ℕ) := Ultrafilter.of atTop
  have hw : (w:Filter (Finset J × ℕ)) ≤ atTop := Ultrafilter.of_le _
  let D : Tower := ⟨Finset J × ℕ,d,hd,w⟩
  let U : I → D.Rows := fun v i => T i v
  have hu (v : I) : U v ∈ unitary D.Rows := by
    exact Unitary.mem_iff.mpr ⟨funext fun i => (Unitary.mem_iff.mp (ht i v).1).1,
      funext fun i => (Unitary.mem_iff.mp (ht i v).1).2⟩
  refine ⟨D,fun v => D.reduce (U v),
    fun v => reduce_unitary (D:=D) (hu v),fun j => ?_⟩
  rw [← reduce_eval]
  apply (reduce_zero _ _).mpr
  exact tail_control j w hw (fun i => ((eval (T i) (L j)).rank:ℝ)/d i)
    (fun i => by positivity) (fun i => he i j)

end BoundaryDomains.RankRing
