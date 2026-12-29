import Statement.Foundations.Alternation.Clock

/-! # The first clock increase and the ordering of transcripts -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
variable {F : Coeff} {d t n : ℕ}

theorem slot_count (n : ℕ) : Fintype.card (Slot n) = 2*n + Nat.clog 2 n + 2 := by
  unfold Slot
  rw [Fintype.card_lex,Fintype.card_sum,Fintype.card_lex,Fintype.card_sum]
  rw [Fintype.card_fin,Fintype.card_fin,width]
  omega

theorem acyclic (n : ℕ) : Acyclic (rules n) := by
  have hm (i : Fin n) : mark i < test i :=
    Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)
  rintro _ _ (⟨i,rfl,rfl⟩|⟨i,j,rfl,rfl,hij⟩|⟨i,j,rfl,rfl⟩|⟨i,rfl,rfl⟩)
  · exact hm i
  · exact Sum.Lex.inl_lt_inl_iff.mpr hij
  · exact Sum.Lex.inl_lt_inr _ _
  · exact hm i

theorem clock_space (n : ℕ) : 2*n < 2^width n := by
  have hp := Nat.le_pow_clog (by decide : 1 < 2) n
  have hh : 0 < 2^Nat.clog 2 n := by positivity
  rw [width,pow_add]
  omega

theorem clock_step {a b : ℕ} (hab : a < b) (hb : b ≤ 2*n) :
    ∃ i, (∀ j, j < i → binary n a j = binary n b j) ∧
      binary n a i = false ∧ binary n b i = true := by
  have h := hb.trans_lt (clock_space n)
  have hs : toLex (binary n a) < toLex (binary n b) := by
    rw [binary,dite_eq_left (hab.trans h),binary,dite_eq_left h]
    exact (Fintype.orderIsoFinOfCardEq (Lex (Fin (width n) → Bool))
      (by simp : Fintype.card (Lex (Fin (width n) → Bool)) = 2^width n)).strictMono (show (⟨a,hab.trans h⟩ : Fin (2^width n)) < ⟨b,h⟩ from hab)
  obtain ⟨i,hj,hi⟩ := hs
  exact ⟨i,hj,Bool.lt_iff.mp hi⟩

theorem earlier {a b : ℕ} {m₁ m₂ b₁ b₂ : Fin n → Bool} (hab : a < b) (hb : b ≤ 2*n) :
    toLex (record a m₁ b₁) < toLex (record b m₂ b₂) := by
  obtain ⟨i,hj,ha,hb⟩ := clock_step hab hb
  refine ⟨tick i,?_,Bool.lt_iff.mpr ⟨ha,hb⟩⟩
  intro s hs
  obtain ⟨s,rfl⟩ := toLex.surjective s
  cases s with
  | inl j => exact hj j (Sum.Lex.inl_lt_inl_iff.mp hs)
  | inr j => exact ((Sum.Lex.inl_lt_inr i j).not_gt hs).elim

theorem start_injective (X : SimpleGraph (Fin n)) : Function.Injective (start X) := by
  intro i j h
  have h' := congrFun h (test i)
  change decide (i = i) = decide (i = j) at h'
  simpa using h'

end BoundaryDomains.Flips
