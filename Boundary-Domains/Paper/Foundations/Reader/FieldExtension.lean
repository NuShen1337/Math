import Paper.Foundations.Reader.ReaderTables
import Theoretical.Foundations.Reader.FieldQuestions

/-! # Extension with specified bases over the coefficient field -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {F : Coeff} {K A B D E U : Square d} {R : Question d}
variable {Z : Answer → Block ℂ d m}

theorem realize_field (hr : Resolution K R) (h : Bases R Z) (hz : ∀ a, Entries F (Z a))
    (hu : AxisMap (R (false,false)) (R (true,false)) U)
    (he : Z (true,false) = U * Z (false,false)) :
    ∃ g : Grid d, Complete K g ∧ g.r₁ = R ∧ (∀ p i, Entries F (g.answers p i)) ∧
      ∀ s, g.c₂ (false,s) = graph (R (false,false)) (R (true,false)) U s := by
  let g := questions K (sign R .fst) (sign R .snd) (shift Z secondFlip) (shift Z firstFlip)
  have hg : Complete K g := h.flip_relations hr
  have hq : g.r₁ = R := joint_of_answers hr
  have hf (i) : Entries F (R i) := by
    rw [← h.span i]
    exact (hz i).mul (hz i).star
  have hk : Entries F K := by
    rw [← hr.full]
    exact ((hf _).add (hf _)).add ((hf _).add (hf _))
  refine ⟨g,hg,hq,field_questions hk (field_sign hf _) (field_sign hf _)
    (field_shift hz _) (field_shift hz _),fun s => ?_⟩
  have h' : sign g.c₂ .snd = shift Z firstFlip :=
    joint_second _ (h.shift_symmetry hr firstFlip (by rintro ⟨x,y⟩;simp [firstFlip]))
  rw [hg.outputs,hq,h',h.output hr hu he]

theorem reader_extend_field (T : Table Slot d) (h : Clique T) (hf : totalRank T = d)
    (ht : ∀ i, Entries F (T (.inr i))) (hb : Bases (T ∘ Sum.inl) Z)
    (hz : ∀ a, Entries F (Z a))
    (hu : AxisMap (T (.inl (false,false))) (T (.inl (true,false))) U)
    (he : Z (true,false) = U * Z (false,false)) :
    ∃ W : Table Vertex d, Fits F edge 0 W ∧ W ∘ block .r₁ = T ∧
      (∀ p, totalRank (W ∘ block p) = d) ∧ ∀ s,
      W (.inl (.c₂,false,s)) = graph (T (.inl (false,false))) (T (.inl (true,false))) U s := by
  obtain ⟨g,hg,hq,ha,ho⟩ := realize_field (active_full T h hf) hb hz hu he
  have hw := extends_fits (spares h) hg
  refine ⟨extend g (T ∘ Sum.inr),⟨hw.proj,?_,hw.edge⟩,
    funext (by rintro (a|i); exact congrFun hq a; rfl),extends_full (spares h) hg,ho⟩
  rintro (⟨p,a⟩|i)
  · exact ha p a
  · exact ht i

end BoundaryDomains.Reader
