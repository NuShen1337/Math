import Theoretical.Foundations.EdgeContexts.ProductAnswers
import Theoretical.Foundations.EdgeContexts.ReadContexts

/-! # A rank-tight realization of oracular graph homomorphisms at each fixed order -/

noncomputable section
namespace BoundaryDomains.Oracular

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable {d : ℕ} {F : Coeff} {P : Table (V × W) d}
variable {Q : Table (Cell G H) d}

theorem product_measurement (hp : Map F G H P) :
    Fits F (graph G H).Adj 0 (extend G H P) ∧
      totalRank (extend G H P) = count G * d ∧ singles (extend G H P) = P := by
  have hs : singles (extend G H P) = P := by
    funext p
    exact (hp.proj p.1 p.2).idem
  refine ⟨product_fits hp,(contexts_full (product_fits hp)).mpr ⟨?_,product_complete hp⟩,hs⟩
  rw [hs]
  exact hp.complete

theorem unique_marginals (hq : Fits F (graph G H).Adj 0 Q)
    (ht : totalRank Q = count G * d) :
    Map F G H (singles Q) ∧ extend G H (singles Q) = Q := by
  have hr := read_measurement hq ht
  refine ⟨hr,?_⟩
  funext c
  rcases c with p|⟨e,a⟩
  · exact (hr.proj p.1 p.2).idem
  change singles Q (e.val.1,a.val.1) * singles Q (e.val.2,a.val.2) = joint Q e a
  rw [product_marginal hq ht,sum_eq_single a]
  · exact ite_eq_left rfl
  · exact fun b _ h => ite_eq_right fun he => h (Subtype.ext he.symm)
  · simp

theorem full_score (F : Coeff) (G : SimpleGraph V) (H : SimpleGraph W) (hd : 0 < d) :
    (∃ P : Table (V × W) d, Map F G H P) ↔
      optimum F (graph G H).Adj d 0 = count G := by
  have hm (Q : Table (Cell G H) d) : score Q = count G ↔ totalRank Q = count G * d := by
    rw [score,div_eq_iff (by positivity)]
    norm_cast
  obtain ⟨Q,hq,he⟩ := optimum_attained F (graph G H).Adj d le_rfl
  constructor
  · rintro ⟨P,hp⟩
    obtain ⟨hf,ht,_⟩ := product_measurement hp
    refine le_antisymm ?_ (((hm _).mpr ht).symm.le.trans hf.le_optimum)
    rw [← he,score,div_le_iff₀ (by positivity)]
    exact_mod_cast upper_count hq
  intro h
  exact ⟨_,(unique_marginals hq ((hm Q).mp (he.trans h))).1⟩

end BoundaryDomains.Oracular
