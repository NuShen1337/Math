import Theoretical.Inverse.PrintLanguage.TraceTape

/-! # Every nonempty request comes from a specific time -/

noncomputable section
namespace BoundaryDomains.Counter

open Controller Finset
open scoped Classical

variable {i j k l m n a b r : ℕ} {s t u v : File} {p q : Cmd}
  {w w' : List Action}

variable {f : ℕ → Mark} {T D : ℕ → ℕ} {W : ℕ → List Action} {c : Cursor}
  {x : Request} {allowed : Request → Prop}

theorem mem_offer (x y : Request) : x ∈ offer y ↔ y=x ∧ x≠.skip := by
  by_cases h : y=.skip
  · subst y; simp; simp [offer]; tauto
  simp [offer,h]
  grind

theorem read_requests (x : Request) (f : ℕ → Mark) (a n : ℕ) :
    x ∈ report initial (readWord f a n) ↔ ∃ j < n, query f a j=x ∧ x≠.skip := by
  induction n with
  | zero => simp [report,readWord,slice]
  | succ n ih =>
    rw [report_succ,List.mem_append,ih,mem_offer]
    constructor
    · rintro (⟨j,hj,he⟩|he)
      · exact ⟨j,by omega,he⟩
      · exact ⟨n,by omega,he⟩
    rintro ⟨j,hj,he⟩
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|hlt
    · exact .inr he
    · exact .inl ⟨j,hlt,he⟩

end BoundaryDomains.Counter
