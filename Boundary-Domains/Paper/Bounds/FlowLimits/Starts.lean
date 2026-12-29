import Statement.Bounds.FlowLimits.Observation
import Paper.Bounds.Flow.Dissipation
import Paper.Bounds.Spectra.GramInput

/-! # Every strict positive table gives a run, including the maximizing tables -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem Run.bounds (v : Run E) (ht : 0 ≤ T) :
    score v.initial ≤ v.reading T ∧ v.reading T ≤ Fintype.card V :=
  rank_bounds v.order_pos v.positive (v.proj T ht) (v.ranks T ht)

theorem start_run (hp : Fits .complex E 0 P) (hd : 0 < d) (h : 0 < totalRank P) :
    ∃ v : Run E, v.order = d ∧ ∀ t ≥ 0, score P ≤ v.reading t := by
  obtain ⟨Q,hq,he⟩ := global_path hp.proj
  let v : Run E := ⟨d,P,Q,hd,h,hp,hq,fun t ht i => (he t ht i).1,
    fun t ht i => (he t ht i).2⟩
  exact ⟨v,rfl,fun _ ht => (v.bounds ht).1⟩

theorem rank_of_positive_score (h : 0 < score P) : 0 < totalRank P := by
  by_contra! hh
  simp [score,Nat.eq_zero_of_le_zero hh] at h

theorem optimal_run [Nonempty V] (hL : ∀ v, ¬E v v) (hd : 0 < d) :
    ∃ v : Run E, v.order = d ∧ ∀ t ≥ 0, optimum .complex E d 0 ≤ v.reading t := by
  obtain ⟨P,hp,he,h⟩ := Spectral.positive_optimizer .complex hL hd (le_refl 0)
  rw [← he]
  exact start_run hp hd (rank_of_positive_score h)

theorem Run.le_best (v : Run E) (ht : 0 ≤ T) : v.reading T ≤ best E T :=
  le_csSup (show BddAbove (Set.range (fun u : Run E => u.reading T)) from
    ⟨Fintype.card V,by rintro _ ⟨u,rfl⟩;exact (u.bounds ht).2⟩) ⟨v,rfl⟩

theorem Run.le_restricted (v : Run E) (ht : 0 ≤ T) (hd : v.order ≤ n) :
    v.reading T ≤ restricted E n T := by
  refine le_csSup (s := {a | ∃ u : Run E, u.order ≤ n ∧ u.reading T = a})
    ⟨Fintype.card V,?_⟩ ⟨v,hd,rfl⟩
  rintro _ ⟨u,_,rfl⟩
  exact (u.bounds ht).2

end BoundaryDomains.Bounds.Flow
