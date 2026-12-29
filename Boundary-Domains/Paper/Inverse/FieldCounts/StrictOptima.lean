import Paper.Inverse.FieldCounts.StrictComparison
import Paper.Inverse.Continuity.SharpEndpoints

/-! # The strict endpoint of each graph over the original coefficients -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Program Factor

variable [Fintype J]

theorem strict_of_comparisons [Fintype W] (E : W → W → Prop)
    (q : ℕ) (f : J → Expr V) {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (h : ∀ m, 0 < m → price F f (m*k) 0 ≤ (q:ℝ) - optimum F E (11*m) 0)
    (g : ∀ m, 0 < m → (q:ℝ) - optimum F E (11*(m*r)) 0 ≤ price F f m 0) :
    (q:ℝ) - strict F E = best F f 0 := by
  apply le_antisymm
  · apply le_best
    intro m hm
    exact (sub_le_sub_left (optimum_le_envelope F E (d := 11*(m*r))
      (by positivity) (le_refl 0)) _).trans (g m hm)
  · rw [le_sub_comm]
    apply envelope_le (le_refl 0)
    intro d hd P hp
    have he := optimum_multiple F E (le_refl 0) hd (m := 11*d) (by positivity) (dvd_mul_left _ _)
    exact hp.le_optimum.trans (he.trans (le_sub_comm.mp
      ((best_le F f 0 (Nat.mul_pos hd hk)).trans (h d hd))))

theorem global_strict_comparison_on [Fintype V] (L : J → Row V) (f : J → Expr V)
    (h : ∀ j, ∀ {m : ℕ} (Y : Table V m), (L j).value Y = eval Y (f j)) :
    let H := undirected _ (global_irrefl L)
    ∀ F : Coeff,
      (∀ m, 0 < m → price F f (m*copies F) 0 ≤
        (globalQuota L:ℝ) - optimum F H.Adj (11*m) 0) ∧
      (∀ m, 0 < m → (globalQuota L:ℝ) - optimum F H.Adj (11*(m*copies F)) 0 ≤
        price F f m 0) ∧ (globalQuota L:ℝ) - strict F H.Adj = best F f 0 := by
  let H := undirected _ (global_irrefl L)
  have he : ∀ F d z, optimum F H.Adj d z = optimum F (globalEdge L) d z :=
    fun F d z => undirected_optimum F _ _ d z
  refine fun F => ?_
  have a (m) (hm : 0 < m) : price F f (m*copies F) 0 ≤
      (globalQuota L:ℝ) - optimum F H.Adj (11*m) 0 := by
    rw [he]
    exact global_field_read f (fun j => h j) hm
  have b (m) (hm : 0 < m) : (globalQuota L:ℝ) - optimum F H.Adj (11*(m*copies F)) 0 ≤
      price F f m 0 := by
    rw [he]
    exact global_field_write L f (fun j => h j) hm
  exact ⟨a,b,strict_of_comparisons _ _ f (copies_pos F) (copies_pos F) a b⟩

theorem global_strict_comparison [Fintype V] (L : J → Row V) (f : J → Expr V)
    (h : ∀ j, ∀ {m : ℕ} (Y : Table V m), (L j).value Y = eval Y (f j)) :
    ∃ H : SimpleGraph (GlobalGraph L), ∀ F : Coeff,
      (∀ m, 0 < m → price F f (m*copies F) 0 ≤
        (globalQuota L:ℝ) - optimum F H.Adj (11*m) 0) ∧
      (∀ m, 0 < m → (globalQuota L:ℝ) - optimum F H.Adj (11*(m*copies F)) 0 ≤
        price F f m 0) ∧ (globalQuota L:ℝ) - strict F H.Adj = best F f 0 := by
  exact ⟨undirected _ (global_irrefl L),global_strict_comparison_on L f h⟩

theorem sharp_short_strict (L : J → Row V) (f : J → Expr V)
    (h : ∀ j, ∀ {m : ℕ} (Y : Table V m), (L j).value Y = eval Y (f j)) :
    ∃ H : SimpleGraph (Sharp L (2^240)), ∀ F : Coeff,
      (∀ m, 0 < m → price F f (m*copies F) 0 ≤
        (quota L (2^240):ℝ) - optimum F H.Adj (11*m) 0) ∧
      (∀ m, 0 < m → (quota L (2^240):ℝ) - optimum F H.Adj (11*(m*copies F)) 0 ≤
        price F f m 0) ∧ (quota L (2^240):ℝ) - strict F H.Adj = best F f 0 := by
  obtain ⟨H,he⟩ := sharp_simple L (2^240)
  refine ⟨H,fun F => ?_⟩
  have a (m) (hm : 0 < m) : price F f (m*copies F) 0 ≤
      (quota L (2^240):ℝ) - optimum F H.Adj (11*m) 0 := by
    rw [he]
    exact sharp_field_read f (by decide) (fun j => h j) hm
  have b (m) (hm : 0 < m) : (quota L (2^240):ℝ) - optimum F H.Adj (11*(m*copies F)) 0 ≤
      price F f m 0 := by
    rw [he]
    exact sharp_field_write L _ f (fun j => h j) hm
  exact ⟨a,b,strict_of_comparisons _ _ f (copies_pos F) (copies_pos F) a b⟩

theorem original_strict_read [Short.IndexOrder J] (f : J → Expr V)
    (L : Fin (Short.rows f).length → Row (Short.Wires f))
    (h : ∀ j, ∀ Y : Table (Short.Wires f) (m*copies F),
      (L j).value Y = eval Y (Short.shorten f j)) (hm : 0 < m) :
    price F f (m*copies F) 0 ≤ (quota L (2^240):ℝ) -
      optimum F (sharpGraph L (2^240)) (11*m) 0 := by
  have ha := Short.read_price f F (m*copies F) 0 (le_refl 0)
  rw [mul_zero] at ha
  exact ha.trans (sharp_field_read _ (by decide) h hm)

end BoundaryDomains.Compiler
