import Theoretical.Inverse.CornerPayment.RepeatCorner
import Theoretical.Inverse.Dimension.DimensionLaw
import Paper.Inverse.TracePacking.ProductOptimum
import Paper.Foundations.Packing.JoinSoft
import Theoretical.Inverse.CornerPayment.ChargeBound

/-! # A join argument for the soft value inside any tracial corner -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset
open scoped Classical

variable {R I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B P Q X Y Z U H : R}
  {D : Scale R} {L : Subring R} {F : Coeff}

variable {G : SimpleGraph (Fin n)} {e : Finset (Fin n × Fin n)}

open Filter Topology
variable {w : Ultrafilter ℕ}

theorem soft_many (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop)
    [Fintype I] (G : SimpleGraph I) (k : ℕ) :
    soft .complex (many k G).Adj ≤ k*soft .complex G.Adj := by
  obtain ⟨Y,hY,hy⟩ := (product_maximum w hw (many k G).Adj).1
  have he (i : Fin k) : Packed G.Adj (fun a => Y (i,a)) :=
    ⟨fun a => hY.proj _,fun a b h => hY.edge _ _ ⟨rfl,h⟩⟩
  rw [← hy,Fintype.sum_prod_type]
  refine (sum_le_sum (s:=univ) (fun i _ => packed_upper hw (he i))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem soft_corner (hw : (w : Filter ℕ) ≤ atTop) {D : Scale (Tracial.Product w)}
    (ht : ∀ a, D.tr a=(Tracial.tau w a).re) {P : Tracial.Product w}
    (hp : IsStarProjection P) {g : Fin n → Tracial.Product w}
    (hg : Packed G.Adj g) (hi : ∀ i, P*g i=g i) :
    ∑ i, D.tr (g i) ≤ soft .complex G.Adj * D.tr P := by
  obtain ⟨h₀,h₁,_⟩ := graph_range G .complex
  have hu : D.tr P ≤ 1 := (D.le (.one _) hp (one_mul _)).trans_eq D.unit
  refine squeeze_join (h₀.trans h₁) (D.pos _ hp) hu ?_
  intro k m
  have he := packed_upper hw (corner_join hp hg hi k m)
  have hl := (graph_range (⊥ : SimpleGraph (Fin m)) .complex).2.2
  rw [soft_join] at he
  refine le_trans ?_ (max_le_max (soft_many w hw G k) hl)
  refine le_trans ?_ he
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
    ← ht,map_sub,D.unit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

end BoundaryDomains.Payment
