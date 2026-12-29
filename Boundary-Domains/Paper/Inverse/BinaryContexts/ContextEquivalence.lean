import Paper.Inverse.BinaryContexts.ContextOperators

/-! # Full score at a fixed order and a commuting sign model -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}
variable {D : Questions C V} {T : Table D.Vertex d}
variable {X : Table V d}

variable [Fintype C]

theorem context_invert (h : Fits F D.graph.Adj 0 T)
    (hd : 0 < d) (hs : score T = Fintype.card C) :
    ∃ X : Table V d, Model D F X ∧ D.realize X = T ∧
      ∀ c i s, spectral 1 (X (D.name c i)) s = D.eventAt T c i s := by
  have hf := (context_full h hd).mp hs
  obtain ⟨X,ho,he,hx⟩ := choose_signs h hf
  obtain ⟨hr,hu⟩ := read_atoms h hf ho hx
  refine ⟨X,⟨ho,he,?_,hu⟩,hr,?_⟩
  · intro c i j
    rw [hx,hx,row_commutes h (hf c)]
  intro c i s
  rw [hx,recorded_spectral (hf c)]

theorem context_iff (D : Questions C V) (F : Coeff) (d : ℕ) :
    Reaches F D.graph.Adj 0 (Fintype.card C) d ↔ 0 < d ∧ ∃ X : Table V d, Model D F X := by
  constructor
  · rintro ⟨hd,T,h,hs⟩
    have ht : score T ≤ Fintype.card C := by
      rw [score,div_le_iff₀ (by positivity)]
      have hb (c : C) : Fintype.card (D.Answers c) ≤
          ∑ i, Fintype.card (D.Answers i) :=
        single_le_sum (f:=fun i => Fintype.card (D.Answers i))
          (fun _ _ => Nat.zero_le _) (mem_univ c)
      exact_mod_cast context_cap h le_rfl hb (by simp)
    obtain ⟨X,hX,_⟩ := context_invert h hd (le_antisymm ht hs)
    exact ⟨hd,X,hX⟩
  rintro ⟨hd,X,h⟩
  obtain ⟨hf,hs⟩ := model_at_cap h hd
  exact ⟨hd,D.realize X,hf,hs.ge⟩

end BoundaryDomains.Binary
