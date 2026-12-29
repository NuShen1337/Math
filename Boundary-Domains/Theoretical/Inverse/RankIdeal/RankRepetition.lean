import Theoretical.Inverse.RankIdeal.BlockArithmetic
import Theoretical.Inverse.RankIdeal.LiftMatrix

/-! # Scaling laws for identities and repeated blocks -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable {D : Tower}

theorem rk_copies [Fintype I] [Fintype J] (k : ℕ) (A : Matrix I J D.Space) :
    D.rk (copies k A) = (k:ℝ) * D.rk A := by
  obtain ⟨X,rfl⟩ := lift_matrix D A
  have he : copies k (X.map D.reduce) = (copies k X).map D.reduce :=
    (Matrix.blockDiagonal_map _ _ (map_zero D.reduce)).symm
  rw [he]
  apply tendsto_nhds_unique (rk_limit (copies k X))
  apply ((rk_limit X).const_mul (k:ℝ)).congr
  intro i
  rw [count,count,panel_copies,flat_copies_rank,Nat.cast_mul,mul_comm _ (k:ℝ),mul_div_assoc]

theorem rk_one (D : Tower) (I : Type) [Fintype I] [DecidableEq I] :
    D.rk (1 : Matrix I I D.Space) = Fintype.card I := by
  have h := rk_limit (D := D) (1 : Matrix I I D.Rows)
  rw [Matrix.map_one _ (map_zero D.reduce) (map_one D.reduce)] at h
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr
  intro i
  rw [count,panel_one,rank_one,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (D.pos i).ne')]

theorem rk_zero (D : Tower) (I J : Type) [Fintype I] [Fintype J] :
    D.rk (0 : Matrix I J D.Space) = 0 := by
  have h := rk_limit (D := D) (0 : Matrix I J D.Rows)
  rw [Matrix.map_zero _ (map_zero D.reduce)] at h
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr
  intro i
  have hz : flat (panel (0 : Matrix I J D.Rows) i) = 0 := rfl
  rw [count,hz,rank_zero,Nat.cast_zero,zero_div]

end BoundaryDomains.RankRing
