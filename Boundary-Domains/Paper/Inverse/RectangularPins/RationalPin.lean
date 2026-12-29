import Paper.Inverse.RectangularPins.TestBounds
import Theoretical.Inverse.RectangularPins.SourceTestRows

/-! # A finite rational certificate for the support trace of a rectangular polynomial -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

theorem rational_support_pin [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
    [Fintype I] [Fintype J] (F : FiniteFactor τ) {X : V → R} (hx : ∀ i, X i ∈ unitary R)
    (f : Matrix I J (Expr V)) {ε : ℝ} (he : 0 < ε) :
    ∃ (P : Matrix J J R) (k l u : ℕ) (q : PinKeys I J k l u → ℚ)
      (Y : Augmented V (PinKeys I J k l u) → R),
      let tests := (pinFrom (fourLetters V q)).checks (f.map (rename Sum.inl))
      Supports (f.map (ringValue (algebraMap ℂ R) X)) P ∧ 2/ε < (k:ℝ) ∧
      l ≤ u ∧ u ≤ Fintype.card J*k ∧
      Y ∘ Sum.inl = X ∧ (∀ i, Y i ∈ unitary R) ∧
      (∀ i, ringValue (algebraMap ℂ R) Y (tests i) = 0) ∧
      ∀ d, 0 < d → ∀ T : Table (Augmented V (PinKeys I J k l u)) d,
        |((flat (f.map (eval (T ∘ Sum.inl)))).rank:ℝ)/d - mtrace τ P| <
          ε + ((∑ i, (eval T (tests i)).rank : ℕ):ℝ)/d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hkp : 0 < k := by
    have hp := (by positivity : (0:ℝ) < 2/ε).trans hk
    exact_mod_cast hp
  obtain ⟨l,u,p,hp,_,hy,hL,hL',hU,_,_,_,hlu,huk,hl,_,_,hu⟩ :=
    pin_source F (f.map (ringValue (algebraMap ℂ R) X)) he hk
  obtain ⟨q,Y,hY,hw,hz⟩ := pin_realization F hx f p
    (pin_rows_zero p _ hp.2.1 hy hL hL' hU)
  exact ⟨p.support,k,l,u,q,Y,hp,hk,hlu,huk,hY,hw,hz,
    fun _ hd T => evaluate_rank_pin hd hkp hl hu (pinFrom (fourLetters V q)) f T⟩

end BoundaryDomains.RankRing
