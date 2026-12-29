import Theoretical.Bounds.AlgebraicFrames.EntryOperations

/-! # Exact products and real multiples of rectangular blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.AlgFrame

open Finset Filter Topology
open scoped Classical ComplexOrder

open FiniteTest Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type*} {K : Type} [RCLike K] {m d : ℕ} {r : V → ℕ}

def block (n : ℕ) (A : Block K m d) : Block K m d := A.map (entry n)

theorem fixed_block {A : Block K m d} (h : ∀ i j, IsAlgebraic ℚ (A i j)) :
    ∀ᶠ n in atTop, block n A = A := by
  have he : ∀ᶠ n in atTop, ∀ i j, entry n (A i j) = A i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => fixed_entry (h i j)
  exact he.mono fun _ hn => Matrix.ext fun i j => hn i j

theorem fixed_I (d : ℕ) :
    ∀ᶠ n in atTop, block n (1 : Block K d d) = 1 := by
  apply fixed_block
  intro i j
  rw [one_apply]
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

theorem column_sum (x y : Fin m → K) :
    ∀ᶠ n in atTop, entry n (∑ i, star (x i) * y i) =
      ∑ i, star (entry n (x i)) * entry n (y i) := by
  have he : ∀ᶠ n in atTop, ∀ i, entry n (star (x i)*y i) =
      star (entry n (x i))*entry n (y i) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [entry_mul (star (x i)) (y i),entry_star (x i)] with n hm hs
    rw [hm,hs]
  filter_upwards [entry_sum univ (fun i => star (x i) * y i),he] with n h hn
  exact h.trans (sum_congr rfl fun i _ => hn i)

theorem gram {b : ℕ} (A : Block K m d) (B : Block K m b) :
    ∀ᶠ n in atTop, block n (Aᴴ*B) = (block n A)ᴴ * block n B := by
  have he : ∀ᶠ n in atTop, ∀ i j,
      entry n ((Aᴴ*B) i j) = ((block n A)ᴴ * block n B) i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    simp only [mul_apply,conjTranspose_apply,block,map_apply]
    exact column_sum (fun k => A k i) (fun k => B k j)
  exact he.mono fun _ hn => Matrix.ext fun i j => hn i j

theorem block_scale (t : ℝ) (A : Block K m d) :
    ∀ᶠ n in atTop, block n (t • A) = atIndex n t • block n A := by
  have he : ∀ᶠ n in atTop, ∀ i j, entry n (t • (A i j)) = atIndex n t • entry n (A i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => entry_scale t (A i j)
  exact he.mono fun _ hn => Matrix.ext fun i j => hn i j

end BoundaryDomains.Bounds.AlgFrame
