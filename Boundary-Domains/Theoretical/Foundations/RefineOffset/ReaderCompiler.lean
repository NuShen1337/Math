import Theoretical.Foundations.RefineOffset.NumberedReaderEdges
import Theoretical.Foundations.RefineOffset.SiteChecks

/-! # Uniform graph construction for all positive frame sizes -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Reader

variable {A : Type} [Alphabet A] {X : Oracle} {i j k : A → ℕ}

theorem Run.joins_sites (hk : Run X k) (hi : Run X i) (hj : Run X j) (n : ℕ) :
    Computes X (fun a => joinsSites (k a) n (i a) (j a)) := by
  have h₁ : Computes X (fun z : (A × ℕ) × ℕ => z.1.2 ≠ z.2 ∧
      records (k z.1.1) n (i z.1.1) (z.1.2,none) ∧
      records (k z.1.1) n (j z.1.1) (z.2,none)) :=
    (Run.fst.right.neqNat Run.snd).not.and
      (((hk.comp Run.fst.left).read_site (hi.comp Run.fst.left) Run.fst.right _ _).and
        ((hk.comp Run.fst.left).read_site (hj.comp Run.fst.left) Run.snd _ _))
  have h₂ : Computes X (fun z : A × ℕ => ∃ x y : Vertex, Reader.edge x y ∧
      records (k z.1) n (i z.1) (readerPort z.2 x) ∧
      records (k z.1) n (j z.1) (readerPort z.2 y)) := by
    apply Computes.finite_choice
    intro x
    apply Computes.finite_choice
    intro y
    exact (Computes.literal (Reader.edge x) y).and
      (((hk.comp Run.fst).records_port (hi.comp Run.fst) Run.snd _ _).and
        ((hk.comp Run.fst).records_port (hj.comp Run.fst) Run.snd _ _))
  exact ((h₁.ex_le (hk.comp Run.fst)).ex_le hk).or (h₂.ex_lt hk)

theorem Run.reader (hk : Run X k) (n : ℕ) : Run X (fun a => readerGraph (k a) n) := by
  have hn := ((Run.const (n-4)).nadd (hk.nmul (.const n))).nadd
    (hk.nmul (.const (readerWidth n)))
  have ht : Computes X (fun p : A × ℕ × ℕ =>
      joinsSites (k p.1) n p.2.1 p.2.2 ∨ joinsSites (k p.1) n p.2.2 p.2.1) :=
    ((hk.comp Run.fst).joins_sites Run.snd.left Run.snd.right n).or
      ((hk.comp Run.fst).joins_sites Run.snd.right Run.snd.left n)
  exact Run.graph_fin hn ht (fun _ i j => numbered_reader_adj i j)

theorem Run.reader_cap (hk : Run X k) (n : ℕ) :
    Run X (fun a => Correction.cap (k a) n) := by
  exact (Run.const n).nmul ((Run.const 1).nadd (hk.nmul (.const (Fintype.card Prompt))))

end BoundaryDomains.Effective
