import Theoretical.Inverse.FiniteTrace.DiagonalSampling

/-! # Simultaneous approximation of distances to earlier terms -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem row_sampling (hw : (w : Filter ℕ) ≤ atTop)
    (D : ℕ → ℕ → ℕ → ℝ) (d : ℕ → ℕ → ℝ)
    (hD : ∀ i j, Tendsto (D i j) (w : Filter ℕ) (𝓝 (d i j))) :
    ∃ f : ℕ → ℕ, Tendsto f (w : Filter ℕ) atTop ∧
      ∀ᶠ n in (w : Filter ℕ), ∀ i ≤ f n, D i (f n) n < d i (f n) + 1/((f n:ℝ)+1) := by
  let T (n j : ℕ) := ∀ i ≤ j, D i j n < d i j + 1/((j:ℝ)+1)
  apply diagonal_sampling hw T
  intro j
  have ht : ∀ᶠ n in (w : Filter ℕ),
      ∀ i : Fin (j+1), D i j n < d i j + 1/((j:ℝ)+1) :=
    eventually_all.mpr fun i => (hD i j).eventually_lt_const (lt_add_of_pos_right _ (by positivity))
  exact ht.mono fun _ hn i hi => hn ⟨i,by omega⟩

theorem row_close (hw : (w : Filter ℕ) ≤ atTop)
    (D : ℕ → ℕ → ℕ → ℝ) (d : ℕ → ℕ → ℝ)
    (hD : ∀ i j, Tendsto (D i j) (w : Filter ℕ) (𝓝 (d i j)))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, d i j < ε) :
    ∃ f : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ n in (w : Filter ℕ), D i (f n) n ≤ ε := by
  obtain ⟨f,hf,he⟩ := row_sampling hw D d hD
  refine ⟨f,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hc (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with i hi
  have hu := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hf).eventually_lt_const (half_pos hε)
  filter_upwards [he,hf.eventually (eventually_ge_atTop i),hu] with n hn hni hv
  change 1/((f n : ℝ)+1) < ε/2 at hv
  exact (hn i hni).le.trans (by linarith [hN i hi (f n) (hi.trans hni)])

end BoundaryDomains.Tracial
