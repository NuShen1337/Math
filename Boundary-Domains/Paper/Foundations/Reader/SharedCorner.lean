import Theoretical.Foundations.Reader.ReaderBlock
import Theoretical.Foundations.Reader.AxisColumns
import Paper.Foundations.Reader.AxisPauli

/-! # Both directions of the contact test and the common corner -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}
variable {Z : Answer → Block ℂ d m}

theorem read_full {T : Table Vertex d} {F : Coeff} (h : Fits F edge 0 T)
    (hf : ∀ p, totalRank (T ∘ block p) = d) :
    Complete (corner (filler T)) (loadGrid T) := by
  have hr := reader_active h hf
  exact ⟨hr .r₁,hr .r₂,hr .r₃,hr .c₁,hr .c₂,hr .c₃,
    reader_link h ⟨.r₁,.fst,.c₁,.fst⟩ (by simp [contacts]),
    reader_link h ⟨.r₁,.snd,.c₂,.fst⟩ (by simp [contacts]),
    reader_link h ⟨.r₁,.pair,.c₃,.fst⟩ (by simp [contacts]),
    reader_link h ⟨.r₂,.fst,.c₁,.snd⟩ (by simp [contacts]),
    reader_link h ⟨.r₂,.snd,.c₂,.snd⟩ (by simp [contacts]),
    reader_link h ⟨.r₂,.pair,.c₃,.snd⟩ (by simp [contacts]),
    reader_link h ⟨.r₃,.fst,.c₁,.pair⟩ (by simp [contacts]),
    reader_link h ⟨.r₃,.snd,.c₂,.pair⟩ (by simp [contacts]),
    reader_link h ⟨.r₃,.pair,.c₃,.odd⟩ (by simp [contacts])⟩

theorem Complete.at_prompt (h : Complete K g) (p : Prompt) : Resolution K (g.answers p) := by
  cases p
  · exact h.row₁
  · exact h.row₂
  · exact h.row₃
  · exact h.col₁
  · exact h.col₂
  · exact h.col₃

theorem Complete.contact (h : Complete K g) (k : Contact) (hk : k ∈ contacts) :
    Links (g.answers k.row) k.left (g.answers k.column) k.right := by
  simp only [contacts,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.linkA
  · exact h.linkB
  · exact h.linkC
  · exact h.linkD
  · exact h.linkE
  · exact h.linkF
  · exact h.linkG
  · exact h.linkH
  · exact h.linkI

theorem spares {T : Table Slot d} (h : Clique T) : Clique (T ∘ Sum.inr : Table (Fin 7) d) := by
  exact ⟨fun _ => h.proj _,fun i j hn => h.orth _ _ (by simpa)⟩

theorem fill_right {Y : Table (Fin 7) d} (h : Clique Y) (i : Fin 7) :
    corner Y * Y i = 0 := by
  rw [corner,Matrix.sub_mul,Matrix.one_mul,h.left,sub_self]

theorem in_corner {Y : Table (Fin 7) d} (h : Clique Y) (hr : Resolution (corner Y) R)
    (i : Fin 7) (a : Answer) : R a * Y i = 0 ∧ Y i * R a = 0 := by
  have he : R a * Y i = 0 := by rw [← hr.answer_right a,Matrix.mul_assoc,fill_right h,Matrix.mul_zero]
  refine ⟨he,?_⟩
  have h' := congrArg Matrix.conjTranspose he
  rwa [conjTranspose_mul,(h.proj _).hermitian,(hr.proj _).hermitian,conjTranspose_zero] at h'

theorem extended_clique {Y : Table (Fin 7) d} (hy : Clique Y) (h : Complete (corner Y) g)
    (p : Prompt) : Clique (extend g Y ∘ block p) := by
  have hr := h.at_prompt p
  constructor
  · rintro (a|i)
    · exact hr.proj a
    · exact hy.proj i
  · rintro (a|i) (b|j) hn
    · exact hr.orth a b (by simpa using hn)
    · exact (in_corner hy hr j a).1
    · exact (in_corner hy hr i b).2
    · exact hy.orth i j (by simpa using hn)

end BoundaryDomains.Reader
