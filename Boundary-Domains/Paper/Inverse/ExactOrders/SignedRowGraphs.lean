import Paper.Inverse.ExactOrders.LightLedger
import Paper.Inverse.ExactOrders.SharpLedger
import Paper.Foundations.Reader.NativeRowList

/-! # The two specific simple graphs on an arbitrary short input -/

noncomputable section
namespace BoundaryDomains.Compiler

open Program Factor
open scoped Classical Matrix.Norms.L2Operator

variable {J V : Type} [Fintype J] [Fintype V]

/-- The program, the two graphs and the order of the quantifiers are fixed
before a tolerance, an assignment or a field is chosen. -/
theorem signed_row_graphs (L : J → Row V) :
    let H := undirected _ (light_no_loop L)
    let G := undirected _ (sharp_no_loop L (2^240))
    let q := (amount L : ℝ)
    let Q := (quota L (2^240) : ℝ)
    Fintype.card (Light L) = 11 * amount L ∧ amount L ≤ 3161 * Fintype.card J ∧
    Fintype.card (Sharp L (2^240)) = 11 * quota L (2^240) ∧
    ∃ f : J → Expr V,
      (∀ j, ∀ {m : ℕ} (X : Table V m), (L j).value X = eval X (f j)) ∧
      (∀ m, 0 < m →
        price .complex f m 0 / 2^200 ≤ q - optimum .complex H.Adj (11*m) 0 ∧
        q - optimum .complex H.Adj (11*m) 0 ≤ price .complex f m 0 / 11 ∧
        ∃ Y : Table V m, Feasible .complex Y ∧
          (∀ X : Table V m, Feasible .complex X →
            ∑ j, hsSquare ((L j).value Y) ≤ ∑ j, hsSquare ((L j).value X)) ∧
          (∀ z, 0 < z → q - optimum .complex H.Adj (11*m) z ≤
            (∑ j, hsSquare ((L j).value Y)) / (11*z^2)) ∧
          ∀ z, 0 ≤ z → z ≤ 1/40 → ∑ j, hsSquare ((L j).value Y) ≤
             2^200 * (Fintype.card J * z^2 + (q - optimum .complex H.Adj (11*m) z))) ∧
      (∀ m, 0 < m → ∀ z : ℝ, 0 ≤ z → z ≤ 1/2^102 →
        price .complex f m (2^107*z) ≤ Q - optimum .complex G.Adj (11*m) z ∧
        Q - optimum .complex G.Adj (11*m) z ≤ price .complex f m z) ∧
      ∀ F, (∀ m, 0 < m →
        price F f (m*copies F) 0 ≤ Q - optimum F G.Adj (11*m) 0 ∧
        Q - optimum F G.Adj (11*(m*copies F)) 0 ≤ price F f m 0) ∧
        Q - strict F G.Adj = best F f 0 := by
  choose f hf using fun j => (L j).expression
  refine ⟨light_size L,amount_bound L,sharp_size L _,f,hf,fun m hm => ?_,
    fun m hm z hz ht => ?_,fun F => ?_⟩
  · obtain ⟨Y,hY,hmin,hr⟩ := light_minimum L f (fun j => hf j) hm
    simp only [undirected_optimum,hf]
    refine ⟨light_reverse L f (fun j => hf j) hm,
      light_price L f (fun j => hf j) hm le_rfl,Y,hY,hmin,?_,hr⟩
    intro z hz
    obtain ⟨_,_,hopt,hu⟩ := light_square L f (fun j => hf j) hm hz
    exact hu.trans (div_le_div_of_nonneg_right (hopt Y hY) (by positivity))
  · rw [undirected_optimum]
    exact sharp_comparison f (fun j => hf j) hm hz ht
  · have hF (m : ℕ) (hm : 0 < m) := sharp_field_comparison (F:=F) (L:=L) f
      (fun j => hf j) hm
    constructor
    · intro m hm
      rw [undirected_optimum,undirected_optimum]
      exact hF m hm
    · apply strict_of_comparisons _ _ f (copies_pos F) (copies_pos F)
      · intro m hm
        rw [undirected_optimum]
        exact (hF m hm).1
      · intro m hm
        rw [undirected_optimum]
        exact (hF m hm).2

end BoundaryDomains.Compiler
