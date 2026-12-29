import Theoretical.Foundations.Reader.CliqueRank
import Statement.Foundations.Reader.ReaderGraph
import Theoretical.Foundations.Reader.CellEvent

/-! # Removing the same seven filler axes from each full clique -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}
variable {Z : Answer → Block ℂ d m}

theorem sum_answers (R : Question d) : (∑ a, R a) = total R := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,total]
  abel

theorem active_full (T : Table Slot d) (h : Clique T) (hf : totalRank T = d) :
    Resolution (corner (T ∘ Sum.inr)) (T ∘ Sum.inl) := by
  refine ⟨fun _ => h.proj _,fun i j hn => h.orth _ _ (by simpa),?_⟩
  have he := h.full_iff.mp hf
  rw [Fintype.sum_sum_type] at he
  rw [corner,← sum_answers,eq_sub_iff_add_eq]
  exact he

theorem answer_at (T : Table Vertex d) (p : Prompt) (a : Answer) :
    (loadGrid T).answers p a = T (.inl (p,a)) := by
  cases p <;> rfl

theorem reader_clique {T : Table Vertex d} {F : Coeff} (h : Fits F edge 0 T) (p : Prompt) :
    Clique (T ∘ block p) := by
  exact from_edges h _ fun i j he => Or.inl ⟨p,i,j,he,rfl,rfl⟩

theorem reader_active {T : Table Vertex d} {F : Coeff} (h : Fits F edge 0 T)
    (hf : ∀ p, totalRank (T ∘ block p) = d) (p : Prompt) :
    Resolution (corner (filler T)) ((loadGrid T).answers p) := by
  have h' := active_full _ (reader_clique h p) (hf p)
  have he : (loadGrid T).answers p = (T ∘ block p) ∘ Sum.inl :=
    funext fun a => answer_at T p a
  rw [he]
  exact h'

theorem reader_link {T : Table Vertex d} {F : Coeff} (h : Fits F edge 0 T)
    (k : Contact) (hk : k ∈ contacts) :
    Links ((loadGrid T).answers k.row) k.left ((loadGrid T).answers k.column) k.right := by
  intro s t u
  rw [answer_at,answer_at]
  exact norm_le_zero_iff.mp (h.edge _ _ (Or.inr ⟨k,hk,s,t,u,rfl,rfl⟩))

end BoundaryDomains.Reader
