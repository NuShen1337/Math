import Statement.Inverse.Programs.ProgramData

/-! # Rank models over one coefficient field -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type*} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

def rankCost [Fintype J] (L : J → Expr V) (X : Table V d) : ℝ :=
  ((∑ j, (eval X (L j)).rank : ℕ):ℝ)/d

structure RankModel [Fintype J] (F : Coeff) (L : J → Expr V) where
  order : ℕ → ℕ
  positive : ∀ n, 0 < order n
  assign : ∀ n, Table V (order n)
  feasible : ∀ n, Feasible F (assign n)
  limit : Tendsto (fun n => rankCost L (assign n)) atTop (𝓝 0)

end BoundaryDomains.Program
