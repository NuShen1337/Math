import Statement.Inverse.CounterCode.CommonRows

/-! # Membership in the enumerated lists of requests -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

theorem mem_shifts (x : Request) (n : ℕ) :
    x ∈ shifts n ↔ ∃ i : ℕ, i∈(range n).erase 0 ∧ x=.shift i := by
  simp only [shifts,List.mem_map,List.mem_range,mem_erase,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i+1,⟨by omega,by omega⟩,rfl⟩
  rintro ⟨i,⟨hi,hi'⟩,rfl⟩
  cases i with
  | zero => contradiction
  | succ j => exact ⟨j,by omega,rfl⟩

theorem mem_squares (x : Request) (n : ℕ) :
    x ∈ squares n ↔ ∃ i < n, x=.square i := by
  simp [squares,eq_comm]

theorem mem_pairs (x : Request) (n : ℕ) (r : ℕ → ℕ → Prop) (F : ℕ → ℕ → Request) :
    x ∈ pairRows n r F ↔ ∃ i < n, ∃ j < n, r i j ∧ x=F i j := by
  have aux (i j : ℕ) : x ∈ (if r i j then [F i j] else []) ↔ r i j ∧ x=F i j := by
    by_cases h : r i j <;> simp [h]
  simp only [pairRows,List.mem_flatMap,List.mem_range,aux]

end BoundaryDomains.Counter
