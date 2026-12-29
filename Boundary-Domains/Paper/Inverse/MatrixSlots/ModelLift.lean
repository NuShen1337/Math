import Theoretical.Inverse.Programs.HSModel

/-! # Selecting a common finite order for all residuals -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem model_from_filter [Fintype J] {w : Filter ℕ} [w.NeBot] (L : J → Expr I)
    {D : ℕ → ℕ} (hd : ∀ᶠ n in w, 0 < D n) (T : ∀ n, Table I (D n))
    (ht : ∀ n, Feasible .complex (T n))
    (he : ∀ j, Tendsto (fun n => hsSquare (eval (T n) (L j))) w (𝓝 0)) :
    Nonempty (HSModel .complex L) := by
  obtain ⟨u,_,hp,hu⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have h (i : ℕ) : ∃ n, 0 < D n ∧ ∀ j, hsSquare (eval (T n) (L j)) < u i := by
    apply (hd.and _).exists
    exact eventually_all.mpr fun j => (he j).eventually (gt_mem_nhds (hp i))
  choose n hn hb using h
  refine ⟨⟨fun i => D (n i),hn,fun i => T (n i),fun i => ht _,fun j => ?_⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => hs_nonneg _) (fun i => (hb i j).le)

end BoundaryDomains.RankRing
