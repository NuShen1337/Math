import Paper.Inverse.Recovery.GlobalRecovery

/-! # The three conclusions for one fixed undirected graph in Volume I -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable [Fintype J] [Fintype V]

open Program

theorem short_equations_on (L : J → Row V) (f : J → Expr V)
    (h : ∀ j, ∀ {m : ℕ} (X : Table V m), (L j).value X = eval X (f j)) :
    let H := undirected _ (global_irrefl L)
    (∀ m, 0 < m → (globalQuota L:ℝ) - optimum .complex H.Adj (11*m) 0 =
        price .complex f m 0) ∧
      (∀ d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/2^27 →
        optimum .complex H.Adj d z ≤ globalQuota L) ∧
      (∀ m, 0 < m → ∀ z : ℝ, 0 ≤ z → ∀ Y : Table V m, Feasible .complex Y →
        (∀ j, ‖eval Y (f j)‖ ≤ z) →
        ∃ P : Table (GlobalGraph L) (11*m), Fits .complex H.Adj z P ∧
          score P = globalQuota L) := by
  refine ⟨?_,?_,?_⟩
  · intro m hm
    rw [undirected_optimum]
    exact global_exact f (fun j X => h j X) hm
  · intro d hd z hz ht
    rw [undirected_optimum]
    exact global_cap .complex L hd hz (ht.trans (by norm_num))
  · intro m hm z hz Y hy hn
    obtain ⟨P,hp,he⟩ := global_threshold L hy hm hz (fun j => (h j Y).symm ▸ hn j)
    exact ⟨P,(undirected_fits _ _ _).mpr hp,he⟩

theorem short_equations (L : J → Row V) (f : J → Expr V)
    (h : ∀ j, ∀ {m : ℕ} (X : Table V m), (L j).value X = eval X (f j)) :
    ∃ H : SimpleGraph (GlobalGraph L),
      (∀ m, 0 < m → (globalQuota L:ℝ) - optimum .complex H.Adj (11*m) 0 =
        price .complex f m 0) ∧
      (∀ d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/2^27 →
        optimum .complex H.Adj d z ≤ globalQuota L) ∧
      (∀ m, 0 < m → ∀ z : ℝ, 0 ≤ z → ∀ Y : Table V m, Feasible .complex Y →
        (∀ j, ‖eval Y (f j)‖ ≤ z) →
        ∃ P : Table (GlobalGraph L) (11*m), Fits .complex H.Adj z P ∧
          score P = globalQuota L) := by
  exact ⟨undirected _ (global_irrefl L),short_equations_on L f h⟩

end BoundaryDomains.Compiler
