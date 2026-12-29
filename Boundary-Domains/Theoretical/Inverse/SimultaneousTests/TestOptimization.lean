import Theoretical.Inverse.SimultaneousTests.TestIntersections
import Statement.Inverse.SimultaneousTests.SandwichData

/-! # Unitaries and arbitrary bilinear constraints have the same optimum -/

noncomputable section
namespace BoundaryDomains.Simultaneous

open Finset Filter Topology
open scoped Classical ComplexOrder

open Free Program RankRing
variable {R I J V : Type} [Ring R] [StarRing R] (D : Scale R)
variable [Algebra ℂ R]

theorem lifted_value (Z : I ⊕ V → R) (f : Expr V) :
    ringValue (algebraMap ℂ R) Z (rename Sum.inr f) =
      ringValue (algebraMap ℂ R) (Z ∘ Sum.inr) f := by
  induction f <;> simp_all [rename,ringValue]

theorem coupled_cost [Fintype I] [Fintype J]
    (l r : J → I) (M : J → Expr V) (Z : I ⊕ V → R) :
    (∑ a, D.rk (ringValue (algebraMap ℂ R) Z (coupled l r M a))) =
      (∑ i, D.rk (1-Z (.inl i))) +
      ∑ j, D.rk ((1+Z (.inl (l j))) *
        ringValue (algebraMap ℂ R) (Z ∘ Sum.inr) (M j) * (1+Z (.inl (r j)))) := by
  rw [Fintype.sum_sum_type]
  simp [coupled,difference,ringValue,lifted_value,sub_eq_add_neg]

theorem reflection {P : R} (hp : IsStarProjection P) :
    P+P-1 ∈ unitary R ∧ D.rk (1-(P+P-1)) = 1-D.tr P := by
  constructor
  · have he : (P+P-1)*(P+P-1)=1 := by
      simp only [sub_mul,mul_sub,add_mul,mul_add,sq hp,mul_one,one_mul]
      abel
    constructor <;> simpa only [star_sub,star_add,star_one,sa hp] using he
  · rw [show 1-(P+P-1)=(1-P)+(1-P) by abel,double_rank,D.rank_proj hp.one_sub,map_sub,D.unit]

variable [Fintype I] [Fintype J] {s : ℝ} {l r : J → I} {M : J → Expr V}

theorem write_tests (hs : s ∈ rewards (R:=R) D.tr l r M) :
    (Fintype.card I:ℝ) - s ∈ chargesAt D (coupled l r M) := by
  obtain ⟨X,P,hx,hp,ht,rfl⟩ := hs
  let Z : I ⊕ V → R := Sum.elim (fun i => P i + P i - 1) X
  refine ⟨Z,?_,?_⟩
  · rintro (i|v)
    · exact (reflection D (hp i)).1
    · exact hx v
  rw [coupled_cost]
  have hm (i : I) : 1+Z (.inl i) = P i + P i := by
    change 1+(P i+P i-1)=_
    abel
  have he (j : J) :
      (1+Z (.inl (l j)))*ringValue (algebraMap ℂ R) (Z ∘ Sum.inr) (M j)*(1+Z (.inl (r j))) = 0 := by
    rw [hm,hm,show Z ∘ Sum.inr = X by rfl]
    simp only [add_mul,mul_add,ht,add_zero]
  have hv (i : I) : D.rk (1-Z (.inl i)) = 1-D.tr (P i) := (reflection D (hp i)).2
  simp [he,hv,D.rank_zero,sum_sub_distrib]

theorem read_tests (hs : s ∈ chargesAt D (coupled l r M)) :
    ∃ u ∈ rewards (R:=R) D.tr l r M, (Fintype.card I:ℝ) - s ≤ u := by
  obtain ⟨Z,hz,rfl⟩ := hs
  let X := Z ∘ Sum.inr
  let f (j : J) := ringValue (algebraMap ℂ R) X (M j)
  choose P hp ht hl hr using fun i : I => fixed_corner D (hz (.inl i))
  obtain ⟨Q,hq,_,he,hb⟩ := trim_tests D l r P hp f
  refine ⟨_,⟨X,Q,(fun v => hz (.inr v)),hq,he,rfl⟩,?_⟩
  rw [coupled_cost]
  have hu := sum_le_sum (s := univ) fun j _ => sandwich_fee D (hr (l j)) (hl (r j)) (f j)
  have hg := sum_congr (s₁ := univ) rfl (fun i _ => ht i)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ] at hg
  unfold f X at hb hu
  linarith

theorem optimum_tests (hs : IsLeast (chargesAt D (coupled l r M)) s) :
    IsGreatest (rewards (R:=R) D.tr l r M) ((Fintype.card I:ℝ)-s) := by
  have hb : ∀ u ∈ rewards (R:=R) D.tr l r M, u ≤ (Fintype.card I:ℝ)-s :=
    fun _ hu => le_sub_comm.mp (hs.2 (write_tests D hu))
  obtain ⟨u,hu,he⟩ := read_tests D hs.1
  exact ⟨(le_antisymm (hb u hu) he).symm ▸ hu,fun _ => hb _⟩

end BoundaryDomains.Simultaneous
