import Statement.Foundations.GroupProgram.WordTestData
import Theoretical.Foundations.GroupProgram.KeyLaws

/-! # Suffix products of the prescribed word and signed root labels -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Forms LocalRepair RankCost Program Short
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d n a b : ℕ} {F : Coeff} {t : ℝ}

variable {T U V : Table d} {X : BoundaryDomains.Table (Register b n) d} {w : Text}

theorem read_conjugate {W : Type} (X : BoundaryDomains.Table W d) (v : Atom W) :
    (conjugate v).read X = (v.read X)ᴴ := by
  induction v with
  | one => rw [conjugate,atom_one,conjTranspose_one]
  | var => rfl
  | rev i => change X i = ((X i)ᴴ)ᴴ;rw [conjTranspose_conjTranspose]
  | neg v ih => rw [conjugate,atom_neg,atom_neg,ih,conjTranspose_neg]

theorem tail_zero (T U V : Table d) :
    tailValue T U V (mainWord Order) 0 = phase T U V := by
  rw [tailValue,List.drop_zero,phase]

theorem tail_step (T U V : Table d) {k : ℕ} (hk : k < w.length) :
    tailValue T U V w k =
      (evaluate (readRoots T U V) (atLetter w k)).val * tailValue T U V w (k+1) := by
  unfold tailValue atLetter
  rw [List.getElem?_eq_getElem hk,List.drop_eq_getElem_cons hk]
  rfl

theorem tail_last (T U V : Table d) {k : ℕ} (hk : w.length = k+1) :
    tailValue T U V w k = (evaluate (readRoots T U V) (atLetter w k)).val := by
  rw [tail_step T U V (by omega)]
  simp only [tailValue,← hk,List.drop_length,List.map_nil,List.prod_nil,mul_one]

theorem phase_label (h : ∀ i g, entry X i g = (tableAt T U V i g).val)
    (hi : ∀ i g, (entry X i g)ᴴ = ((tableAt T U V i g)⁻¹).val) (s : Symbol Order) :
    (nameRoot b n s).read X = (evaluate (readRoots T U V) s).val := by
  rcases s with ⟨⟨i,x⟩,r⟩
  fin_cases i <;> cases r <;> simp only [nameRoot,evaluate,Bool.false_eq_true,↓reduceIte,read_conjugate]
  · exact h 1 _
  · exact hi 1 _
  · exact h 0 _
  · exact hi 0 _
  · exact h 2 _
  · exact hi 2 _

end BoundaryDomains.RootTable
