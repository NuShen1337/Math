import Statement.Inverse.Shortening.ChainData
import Theoretical.Inverse.Averages.GateEval

/-! # Expanding rational star polynomials into signed words -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem word_mem (w : Wrd V) (hx : Feasible F X) : wordValue X w ∈ unitary (Square d) := by
  induction w with
  | nil => exact one_mem _
  | cons a w ih =>
    rw [wordValue]
    refine mul_mem ?_ ih
    rcases a with ⟨a,_|_⟩
    · exact (hx a).1
    · exact (star (⟨X a,(hx a).1⟩ : unitary (Square d))).property

theorem word_append (X : Table V d) (w u : Wrd V) :
    wordValue X (w ++ u) = wordValue X w * wordValue X u := by
  induction w with
  | nil => rw [List.nil_append,wordValue,Matrix.one_mul]
  | cons a w ih => simp only [List.cons_append,wordValue,ih,Matrix.mul_assoc]

theorem turned (X : Table V d) (w : Wrd V) :
    wordValue X (turn w) = (wordValue X w)ᴴ := by
  induction w with
  | nil => exact (conjTranspose_one).symm
  | cons a w ih =>
    rw [show turn (a::w) = turn w ++ [(a.1,!a.2)] by simp [turn],word_append,
      ih]
    simp only [wordValue,Matrix.mul_one,conjTranspose_mul]
    rcases a with ⟨v,_|_⟩ <;> simp [letter,Atom.read,Atom.term,eval]

theorem polynomial_add (X : Table V d) (L M : List (Term V)) :
    polynomial X (L++M) = polynomial X L + polynomial X M := by
  simp [polynomial]

theorem term_times (X : Table V d) (p : Term V) (M : List (Term V)) :
    polynomial X (M.map fun q => (p.1*q.1,p.2++q.2)) =
      ((p.1:ℂ) • wordValue X p.2)*polynomial X M := by
  induction M with
  | nil => simp [polynomial]
  | cons a l ih =>
    simp only [polynomial,List.map_cons,List.sum_cons] at ih ⊢
    rw [Matrix.mul_add,ih,word_append,Rat.cast_mul]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm (a.1:ℂ) (p.1:ℂ)]

theorem polynomial_mul (X : Table V d) (L M : List (Term V)) :
    polynomial X (times L M) = polynomial X L * polynomial X M := by
  induction L with
  | nil => simp [times,polynomial]
  | cons a l ih =>
    rw [show times (a::l) M = (M.map fun q => (a.1*q.1,a.2++q.2)) ++ times l M by rfl,
      polynomial_add,term_times,ih,← Matrix.add_mul]
    rfl

theorem polynomial_star (X : Table V d) (L : List (Term V)) :
    polynomial X (L.map fun p => (p.1,turn p.2)) = (polynomial X L)ᴴ := by
  induction L with
  | nil => simp [polynomial]
  | cons a l ih =>
    simp only [polynomial,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,turned,conjTranspose_add,conjTranspose_smul,star_ratCast]

theorem expand_value (X : Table V d) (p : Expr V) : polynomial X (expand p) = eval X p := by
  induction p with
  | var v => simp [expand,polynomial,wordValue,letter,Atom.read,Atom.term,eval]
  | const q => simp [expand,polynomial,wordValue,eval]
  | add f g hf hg => rw [expand,polynomial_add,hf,hg,eval]
  | mul f g hf hg => rw [expand,polynomial_mul,hf,hg,eval]
  | adj f hf => rw [expand,polynomial_star,hf,eval]

end BoundaryDomains.Short
