import Theoretical.Inverse.Rounding.Carry

/-! # Two alternating matchings and the fifth matrix of integer digits -/

noncomputable section
namespace BoundaryDomains.Rounding

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {A B C D E : Square d} {x y t u : ℝ}

theorem scalar_ceil (d : ℕ) (hx : 0 ≤ x) : (x • head d).rank ≤ ⌈x⌉₊ := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp
  · exact (scalar_rank d x).trans (Nat.ceil_pos.mpr h)

theorem last_site (x : Fin 1 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ C D E : Square 1, Effect C ∧ Effect D ∧ Effect E ∧
      head 0+C+D+E = 1+1+diagReal x+t • head 0 ∧
      1+C.rank+D.rank+E.rank ≤ 2+⌈t+∑ i, x i⌉₊ := by
  have hh : head 0 = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [head]
  have hf : diagReal x = x 0 • head 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [head,diagReal]
  obtain ⟨q,u,hq,hu,hu',he,hs⟩ := fractional_step (hx 0).1 (hx 0).2 ht ht'
  have hq' : (q:ℝ) ≤ 1 := by exact_mod_cast hq
  refine ⟨1,u • head 0,(q:ℝ) • head 0,⟨PosSemidef.one,by rw [sub_self]; exact PosSemidef.zero⟩,
    scalar_effect _ hu hu',scalar_effect _ (Nat.cast_nonneg q) hq',?_,?_⟩
  · rw [hf,add_assoc (head 0+1),← add_smul,add_assoc (1+1:Square 1),
      ← add_smul,add_comm u,add_comm (x 0),← he,hh]
  · have h₁ := scalar_ceil 0 hu
    have h₂ := scalar_ceil 0 (Nat.cast_nonneg (α := ℝ) q)
    have h₃ := hs 0 le_rfl
    simp only [add_zero] at h₃
    rw [Nat.ceil_natCast] at h₂
    rw [Fin.sum_univ_one,h₃,rank_one,Fintype.card_fin]
    omega

theorem carry_path (d : ℕ) (x : Fin (d+1) → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ A B C D E : Square (d+1),
      A.PosSemidef ∧ (1-head d-A).PosSemidef ∧
      B.PosSemidef ∧ (1-head d-B).PosSemidef ∧ Effect C ∧ Effect D ∧ Effect E ∧
      head d+A+B+C+D+E = 1+1+diagReal x+t • head d ∧
      1+A.rank+B.rank+C.rank+D.rank+E.rank ≤ 2*(d+1)+⌈t+∑ i, x i⌉₊ := by
  induction d generalizing t with
  | zero =>
    obtain ⟨C,D,E,hC,hD,hE,he,hr⟩ := last_site x hx ht ht'
    have h := push_psd (PosSemidef.one : (1 : Square 0).PosSemidef)
    rw [push_one] at h
    refine ⟨0,0,C,D,E,PosSemidef.zero,by simpa using h,PosSemidef.zero,by simpa using h,
      hC,hD,hE,by simpa using he,by simpa using hr⟩
  | succ d ih =>
    obtain ⟨q,u,hq,hu,hu',he,hs⟩ := fractional_step (hx 0).1 (hx 0).2 ht ht'
    obtain ⟨A,B,C,D,E,hA,hA',hB,hB',hC,hD,hE,hS,hR⟩ :=
      ih (fun i => x i.succ) (fun i => hx i.succ) hu hu'
    obtain ⟨P,Q,hP,hQ,hP',hQ',hp,hq',hc⟩ := matched_pair d hu hu'
    obtain ⟨h₁,h₂⟩ := push_effect hC
    obtain ⟨h₃,h₄⟩ := push_effect hD
    obtain ⟨h₅,h₆⟩ := add_digit hq hE
    refine ⟨push _ C,push _ D,P+push _ A,Q+push _ B,(q:ℝ) • head _+push _ E,
      h₁,h₂,h₃,h₄,add_edge hA hA' hP hP',add_edge hB hB' hQ hQ',h₅,
      step_sum x he hc hS,?_⟩
    rw [Fin.sum_univ_succ,hs _ (sum_nonneg (fun i _ => (hx i.succ).1))]
    have h₇ := (rank_add_bound P (push _ A)).trans (Nat.add_le_add hp (push_rank A))
    have h₈ := (rank_add_bound Q (push _ B)).trans (Nat.add_le_add hq' (push_rank B))
    have h₉ := push_rank C
    have h₁₀ := push_rank D
    omega

end BoundaryDomains.Rounding
