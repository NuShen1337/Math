import Statement.Inverse.ArenaTransfer.ExpandedLabels
import Theoretical.Foundations.GameCoding.FiniteRead

/-! # Numbering the answers and identifying the directed tests -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

theorem entry_index (x : Fin m) (a : Fin n) :
    (entry x a).val = x.val*n + a.val := by
  change a.val + n*x.val = _
  ac_rfl

theorem source_entry (x : Fin m) (a : Fin n) : source (entry x a) = x := by
  simp only [source,entry,Equiv.symm_apply_apply]

theorem response_entry (x : Fin m) (a : Fin n) : response (entry x a) = a := by
  simp only [response,entry,Equiv.symm_apply_apply]

theorem entry_decode (i : Fin (m*n)) : entry (source i) (response i) = i := by
  exact finProdFinEquiv.apply_symm_apply i

theorem inside_question (G : Arena m n) (i j : Fin (m*n)) :
    (i,j) ∈ (expandedGame G).inner ↔ i < j ∧ source i = source j := by
  rw [Game.inner,mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

theorem cross_test (G : Arena m n) (i j : Fin (m*n)) :
    (i,j) ∈ (expandedGame G).cross ↔ source i ≠ source j ∧
      G.rejects (source i) (source j) (response i) (response j) := by
  simp only [expandedGame,mem_filter,mem_univ,true_and]

theorem cross_rejection (hs : separate G) (x y : Fin m) (a b : Fin n) :
    (entry x a,entry y b) ∈ (expandedGame G).cross ↔ G.rejects x y a b := by
  rw [cross_test,source_entry,source_entry,response_entry,response_entry]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  exact (hs.zero x).not_gt h.1

end BoundaryDomains.Controller
