import Statement.Foundations.RefineOffset.ReaderNumbering
import Theoretical.Foundations.RefineOffset.FiniteLiterals

/-! # Bounded decoding of arithmetic frame indices and reader ports -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

open Reader

variable {A : Type} [Alphabet A] {X : Oracle} {i j k u : A → ℕ}

theorem Run.site_eq (hi : Run X i) (hj : Run X j) (x y : Option Vertex) :
    Computes X (fun a => (i a,x) = (j a,y)) := by
  exact Computes.pair_eq (hi.neqNat hj) (Computes.literal (fun t => x = t) y)

theorem Run.port_eq (hi : Run X i) (hj : Run X j) (x : Vertex) (y : Option Vertex) :
    Computes X (fun a => readerPort (i a) x = (j a,y)) := by
  by_cases hf : x = Correction.selected false
  · simp only [readerPort,hf,↓reduceIte]
    exact (Run.const 0).site_eq hj _ _
  by_cases ht : x = Correction.selected true
  · simp only [readerPort,ht,↓reduceIte]
    exact hi.succ.site_eq hj _ _
  simp only [readerPort,hf,ht,↓reduceIte]
  exact hi.site_eq hj _ _

theorem Run.read_site (hk : Run X k) (hi : Run X i) (hu : Run X u)
    (n : ℕ) (v : Option Vertex) :
    Computes X (fun a => records (k a) n (i a) (u a,v)) := by
  have h₁ := (hi.nlt (.const (n-4))).and ((Run.const 0).site_eq hu none v)
  have h₂ : Computes X (fun z : (A × ℕ) × ℕ =>
      n-4 + (z.2 + n*z.1.2) = i z.1.1 ∧ (z.1.2+1,none) = (u z.1.1,v)) :=
    (((Run.const (n-4)).nadd (Run.snd.nadd ((Run.const n).nmul Run.fst.right))).neqNat
      (hi.comp Run.fst.left)).and (Run.fst.right.succ.site_eq (hu.comp Run.fst.left) _ _)
  have h₃ : Computes X (fun z : A × ℕ => ∃ x : ReaderCell n,
      n-4 + k z.1*n + ((cellIndex n x).val + readerWidth n*z.2) = i z.1 ∧
      readerPort z.2 (block x.1 x.2.1) = (u z.1,v)) := by
    apply Computes.finite_choice
    intro x
    have hb := (Run.const (n-4)).nadd ((hk.comp (Run.fst (B:=ℕ))).nmul (.const n))
    have hd : Run X (fun z : A × ℕ => (cellIndex n x).val + readerWidth n*z.2) :=
      (Run.const (cellIndex n x).val).nadd ((Run.const (readerWidth n)).nmul Run.snd)
    exact ((hb.nadd hd).neqNat (hi.comp Run.fst)).and
      (Run.snd.port_eq (hu.comp Run.fst) _ _)
  exact h₁.or (((h₂.ex_lt (.const n)).ex_lt hk).or (h₃.ex_lt hk))

theorem Run.records_port (hk : Run X k) (hi : Run X i) (hj : Run X j)
    (n : ℕ) (x : Vertex) :
    Computes X (fun a => records (k a) n (i a) (readerPort (j a) x)) := by
  by_cases hf : x = Correction.selected false
  · simp only [readerPort,hf,↓reduceIte]
    exact hk.read_site hi (.const 0) _ _
  by_cases ht : x = Correction.selected true
  · simp only [readerPort,ht,↓reduceIte]
    exact hk.read_site hi hj.succ _ _
  simp only [readerPort,hf,ht,↓reduceIte]
  exact hk.read_site hi hj _ _

end BoundaryDomains.Effective
