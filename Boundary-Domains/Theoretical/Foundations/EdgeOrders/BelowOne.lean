import Theoretical.Foundations.Tables.DirectSum
import Theoretical.Foundations.Tables.Edge

/-! # All rank totals on an edge below the first jump -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} {E : V → V → Prop} {F : Coeff} {d k b : ℕ} {t z : ℝ}

theorem edge_totals (F : Coeff) (hz : 0 ≤ z) (hu : z < 1) :
    (∃ P : Table Bool d, Fits F (fun x y => x ≠ y) z P ∧ totalRank P = k) ↔ k ≤ d := by
  constructor
  · rintro ⟨P,hP,rfl⟩
    rw [totalRank,Fintype.sum_bool]
    exact hP.edge_rank (u:=true) (v:=false) (by decide) hu
  intro h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  let P : Table Bool k := fun x => if x then 1 else 0
  have hp : Fits F (fun x y => x ≠ y) z P := by
    constructor
    · rintro (_|_)
      · exact projection_zero _
      · exact projection_one _
    · rintro (_|_) i j
      · exact F.zero
      · exact admits_one_matrix F i j
    · rintro (_|_) (_|_) e <;> simp [P] at e ⊢ <;> exact hz
  refine ⟨_,hp.directSum (fits_zero F _ r hz),?_⟩
  simp only [totalRank,fun v => diagonalPair_rank (hp.proj v) (projection_zero r)]
  simp [P]

theorem one_short (F : Coeff) :
    (∀ P : Table Bool 4, Fits F (fun x y => x ≠ y) 0 P → 7/8 ≤ score P →
        totalRank P = 4) ∧
    ∃ P : Table Bool 8, Fits F (fun x y => x ≠ y) 0 P ∧ totalRank P = 7 ∧
      score P = 7/8 := by
  constructor
  · intro P hp hs
    have hi : totalRank P ≤ 4 := (edge_totals F le_rfl zero_lt_one).mp ⟨P,hp,rfl⟩
    have hs' : (4:ℝ) ≤ totalRank P := by
      have h := grid_lock (q:=1) (ε:=1/8) (by decide : 0 < 4) (by norm_num) P
        (by norm_num; exact hs)
      unfold score at h
      norm_num at h
      linarith
    exact hi.antisymm (by exact_mod_cast hs')
  obtain ⟨P,hP,hr⟩ := (edge_totals F le_rfl zero_lt_one).mpr (by decide : 7 ≤ 8)
  exact ⟨P,hP,hr,by norm_num [score,hr]⟩

end BoundaryDomains.OrderAudit
