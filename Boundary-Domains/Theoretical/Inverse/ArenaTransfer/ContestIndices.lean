import Theoretical.Inverse.ArenaTransfer.GroupLabels

/-! # Natural numbers for owners, answer numbers and cross-test membership -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

theorem expanded_owner (G : Arena m n) (i : ℕ) :
    (expandContest G).ownerAt i = if i < m*n then i/n else 0 := by
  by_cases h : i < m*n
  · rw [Contest.ownerAt,dite_eq_left (show i < (expandContest G).labels from h),ite_eq_left h]
    rfl
  · rw [Contest.ownerAt,dite_eq_right (show ¬i < (expandContest G).labels from h),ite_eq_right h]

theorem listed_cross (H : Games) (e i j : ℕ) :
    (∃ a ∈ (expandContest (H.arena e)).game.cross, a.1.val = i ∧ a.2.val = j) ↔
    i < H.questions e * H.answers e ∧ j < H.questions e * H.answers e ∧
    i / H.answers e ≠ j / H.answers e ∧
      H.rejects e (i / H.answers e) (j / H.answers e) (i % H.answers e) (j % H.answers e) := by
  constructor
  · rintro ⟨⟨a,b⟩,hab,rfl,rfl⟩
    obtain ⟨hne,hr⟩ := (cross_test (H.arena e) a b).mp hab
    exact ⟨a.isLt,b.isLt,fun h => hne (Fin.ext h),
      (H.rejection e (source a) (source b) (response a) (response b)).mpr hr⟩
  · rintro ⟨hi,hj,hn,hr⟩
    let a : Fin (H.questions e * H.answers e) := ⟨i,hi⟩
    let b : Fin (H.questions e * H.answers e) := ⟨j,hj⟩
    refine ⟨(a,b),(cross_test (H.arena e) a b).mpr ⟨?_,?_⟩,rfl,rfl⟩
    · exact fun h => hn (congrArg Fin.val h)
    · exact (H.rejection e (source a) (source b) (response a) (response b)).mp hr

end BoundaryDomains.Controller
