import Paper.Inverse.BinaryContexts.AtomRelations
import Theoretical.Inverse.BinaryContexts.ExactRows

/-! # Every operator model has a strict table at the full score -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}
variable {D : Questions C V} {T : Table D.Vertex d}
variable {X : Table V d}

theorem atom_orthogonal (h : Model D F X) {u v : D.Vertex}
    (he : D.graph.Adj u v) : D.realize X u * D.realize X v = 0 := by
  rcases u with ⟨c,a⟩
  rcases v with ⟨e,b⟩
  rcases he with ⟨hn,hq⟩|⟨i,j,hv,hb⟩
  · change c=e at hq
    subst e
    have hu : a.val ≠ b.val := fun ha => hn (by rw [Subtype.ext ha])
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    exact conflicting_atoms (a:=a.val) (b:=b.val) (c:=c) (e:=c) h (i:=i) (j:=i) rfl hi
  exact conflicting_atoms (a:=a.val) (b:=b.val) (c:=c) (e:=e) h hv hb

theorem model_table (h : Model D F X) : Fits F D.graph.Adj 0 (D.realize X) := by
  refine ⟨fun u => atom_projection h.operator (h.commute u.1) u.2.val,
    fun u => atom_entries (D:=D) (c:=u.1) h.field u.2.val,fun u v he => ?_⟩
  rw [atom_orthogonal h he,norm_zero]

theorem model_total (h : Model D F X) (c : C) : ∑ a, D.row (D.realize X) c a = 1 := by
  exact accepted_sum c X (h.forbidden c) fun _ => spectral_total 1 _

theorem model_at_cap [Fintype C] (h : Model D F X) (hd : 0 < d) :
    Fits F D.graph.Adj 0 (D.realize X) ∧ score (D.realize X) = Fintype.card C := by
  exact ⟨model_table h,(context_full (model_table h) hd).mpr (model_total h)⟩

end BoundaryDomains.Binary
