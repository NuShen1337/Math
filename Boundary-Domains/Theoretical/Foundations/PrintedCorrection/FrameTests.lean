import Theoretical.Foundations.PrintedCorrection.FrameInjection
import Theoretical.Foundations.Tables.Optimality

/-! # All row and disagreement tests survive passage to independent copies -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

variable {P : Table (Site k) d}

theorem irreflexive (x : Site k) : ¬tests x x := by
  rintro (⟨i,j,h,rfl,h'⟩|⟨j,p,i,t,h,rfl,h'⟩|⟨j,q,r,t,w,h,h'⟩)
  · exact h (Sum.inl.inj h')
  · exact h (row_injective j p h')
  · exact cross_ne j _ _ (Compiler.prompt_ne _ (List.get_mem contacts q)) _ _ (h.symm.trans h')

theorem graph_iff (v w : Copies k n) :
    (graph k n).Adj v w ↔ tests (label v) (label w) ∨ tests (label w) (label v) := by
  change (_ ≠ _ ∧ _) ↔ _
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  exact irreflexive _ (h.elim id id)

theorem edge_bit (v w : Copies k n) : edgeBit v w = true ↔ (graph k n).Adj v w := by
  unfold edgeBit
  simp only [decide_eq_true_eq]
  rfl

theorem lift_graph (h : Fits F tests z P) (n : ℕ) :
    Fits F (graph k n).Adj z (P ∘ label) := by
  refine ⟨fun _ => h.proj _,fun _ => h.coeff _,fun v w hvw => ?_⟩
  rcases (graph_iff v w).mp hvw with hu|hu
  · exact h.edge _ _ hu
  · change ‖P (label v) * P (label w)‖ ≤ z
    rw [← Matrix.l2_opNorm_conjTranspose,conjTranspose_mul,(h.proj _).hermitian,
      (h.proj _).hermitian]
    exact h.edge _ _ hu

theorem main_fits (h : Fits F tests z P) :
    Fits F (fun i j => i ≠ j) z (P ∘ Sum.inl) :=
  ⟨fun _ => h.proj _,fun _ => h.coeff _,fun i j hn => h.edge _ _ (.inl ⟨i,j,hn,rfl,rfl⟩)⟩

theorem row_fits (h : Fits F tests z P) (j : Arm k) (p : Prompt) :
    Fits F (fun i t => i ≠ t) z (P ∘ row j p) :=
  ⟨fun _ => h.proj _,fun _ => h.coeff _,fun i t hn =>
    h.edge _ _ (.inr (.inl ⟨j,p,i,t,hn,rfl,rfl⟩))⟩

theorem cross_fits (h : Fits F tests z P) (j : Arm k) (c : Contact) (hc : c ∈ contacts)
    (r t w : Bool) :
    ‖P (row j c.row (.inl (position c.left r t))) *
      P (row j c.column (.inl (position c.right (!r) w)))‖ ≤ z := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  exact h.edge _ _ (.inr (.inr ⟨j,i,r,t,w,rfl,rfl⟩))

end BoundaryDomains.PrintedCorrection
