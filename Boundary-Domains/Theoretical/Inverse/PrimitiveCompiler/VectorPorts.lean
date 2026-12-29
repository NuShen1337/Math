import Theoretical.Inverse.PrimitiveCompiler.CalculateIndex

/-! # Temporary registers inside one recursion step -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

open List.Vector
variable {σ : Fin n → ℕ} {x : Args n} {f : Args n → ℕ} {g : Args (n+2) → ℕ}

theorem below_rec (ha : Below σ r) : Below (recursiveInputs r σ) (r+3) := by
  intro i
  cases i using Fin.cases with
  | zero => simp [recursiveInputs]
  | succ i =>
    cases i using Fin.cases with
    | zero => change r < r+3; omega
    | succ i => simpa [recursiveInputs] using (ha i).trans_le (Nat.le_add_right r 3)

theorem load_rec (hs : Loaded σ s x) (h₁ : s (r+2)=i) (h₂ : s r=j) :
    Loaded (recursiveInputs r σ) s (i ::ᵥ j ::ᵥ x) := by
  intro a
  cases a using Fin.cases with
  | zero => simpa [recursiveInputs] using h₁
  | succ a =>
    cases a using Fin.cases with
    | zero => rw [get_cons_succ,get_cons_zero]; exact h₂
    | succ i => simpa [recursiveInputs] using hs i

theorem send_back (r : ℕ) (s : File) :
    ∃ t, Does (returnTo (r+3) r) s t ∧ Keeps r s t ∧ t r=s (r+3) ∧
      t (r+1)=s (r+1) ∧ t (r+2)=s (r+2) := by
  obtain ⟨t,ht,_,hr,hk⟩ := transfer (write s r 0) (by omega : r+3 ≠ r)
  refine ⟨t,(reset s r).seq ⟨_,ht⟩,fun i hi => ?_,?_,?_,?_⟩
  · exact (hk i (by omega) hi.ne).trans (away hi.ne _ _)
  · rwa [here,zero_add,away (by omega : r+3≠r)] at hr
  · exact (hk _ (by omega) (by omega)).trans (away (by omega) _ _)
  · exact (hk _ (by omega) (by omega)).trans (away (by omega) _ _)

end BoundaryDomains.Counter
