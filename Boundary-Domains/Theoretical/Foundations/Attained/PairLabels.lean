import Theoretical.Foundations.Attained.WordLaws

/-! # Bijection from pair labels onto all ordered transcript pairs -/

noncomputable section
namespace BoundaryDomains.Attained

open Matrix Effective Flips
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem all_records (q : ℕ) (u v : Word (Fin q)) :
    ∃ i : Fin (bound q), records q i = (u,v) := by
  let x : Fin (2^q) := ⟨indexOf u,index_lt u⟩
  let y : Fin (2^q) := ⟨indexOf v,index_lt v⟩
  let i := finProdFinEquiv (x,y)
  have he : finProdFinEquiv.symm i = (x,y) := finProdFinEquiv.symm_apply_apply _
  have hh : i.val / 2^q = indexOf u := congrArg (fun j => j.1.val) he
  have ht : i.val % 2^q = indexOf v := congrArg (fun j => j.2.val) he
  exact ⟨i,by simp only [records,headNum,tailNum,hh,ht,Nat.mod_eq_of_lt (index_lt u),
    read_index]⟩

theorem records_bijective (q : ℕ) :
    Function.Bijective (fun i : Fin (bound q) => records q i) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,by rw [Fintype.card_fin]; simp [Word,bound]⟩
  rintro ⟨u,v⟩
  exact all_records q u v

theorem legal_exists (a : Board) : inhabitedPairs a ↔ Nonempty (Flip (signed a) (response a)) := by
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨⟨records a.1 i,h⟩⟩
  · rintro ⟨⟨⟨u,v⟩,h⟩⟩
    obtain ⟨i,hi⟩ := all_records a.1 u v
    exact ⟨i,i.isLt,by simpa only [valid,hi] using h⟩

end BoundaryDomains.Attained
