import Theoretical.Foundations.GroupActions.Frobenius

/-! # The orthogonal projection onto a fixed space and commuting averages -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

variable {G : Type} [Group G]

variable {X Y : Type} [Group X] [Group Y]

theorem Isometric.comp {ρ : G →* Sq d} (h : Isometric ρ) (i : X →* G) :
    Isometric (ρ.comp i) := by
  exact fun x => h (i x)

theorem Invariant.comp {ρ : G →* Sq d} {A : Sq d} (h : Invariant ρ A) (i : X →* G) :
    Invariant (ρ.comp i) A := by
  exact fun x => h (i x)

theorem Invariant.sub {ρ : G →* Sq d} {A B : Sq d} (ha : Invariant ρ A)
    (hb : Invariant ρ B) : Invariant ρ (A-B) := by
  intro g
  rw [pull_sub,ha g,hb g]

theorem invariant_inverse {ρ : G →* Sq d} {A : Sq d} {g : G}
    (h : pull (ρ g) A = A) : pull (ρ g⁻¹) A = A := by
  calc
    _ = pull (ρ g⁻¹) (pull (ρ g) A) := by rw [h]
    _ = A := by rw [← pull_mul,← map_mul,mul_inv_cancel,map_one]; simp [pull]

theorem invariant_generate {ρ : G →* Sq d} {i : X →* G} {j : Y →* G}
    (hg : Subgroup.closure (Set.range i ∪ Set.range j) = ⊤) {A : Sq d}
    (hi : Invariant (ρ.comp i) A) (hj : Invariant (ρ.comp j) A) : Invariant ρ A := by
  intro g
  have h : g ∈ Subgroup.closure (Set.range i ∪ Set.range j) := by rw [hg]; trivial
  induction h using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact hi x
    · exact hj y
  | one => simp [pull]
  | mul x y _ _ hx hy => rw [map_mul,pull_mul,hx,hy]
  | inv z _ hz => exact invariant_inverse hz

theorem average_fixed [Fintype G] {ρ : G →* Sq d} {A : Sq d} (h : Invariant ρ A) :
    average ρ A = A := by
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  simp only [average,h _,Finset.sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn.ne']

theorem average_orthogonal [Fintype G] {ρ : G →* Sq d} (h : Isometric ρ) (A : Sq d) :
    PerpFixed ρ (A-average ρ A) := by
  intro B hb
  rw [tprod_sub,tprod_average h hb,sub_self]

theorem PerpFixed.sub {ρ : G →* Sq d} {A B : Sq d} (ha : PerpFixed ρ A)
    (hb : PerpFixed ρ B) : PerpFixed ρ (A-B) := by
  intro C hc
  rw [tprod_sub,ha C hc,hb C hc,sub_zero]

theorem PerpFixed.average [Fintype X] {ρ : G →* Sq d} (h : Isometric ρ) (i : X →* G)
    {A : Sq d} (ha : PerpFixed ρ A) : PerpFixed ρ (average (ρ.comp i) A) := by
  intro B hb
  rw [tprod_average (h.comp i) (hb.comp i),ha B hb]

theorem average_symmetric [Fintype G] {ρ : G →* Sq d} (h : Isometric ρ) (A B : Sq d) :
    tprod (average ρ A) B = tprod A (average ρ B) := by
  rw [← tprod_average h (average_invariant ρ A) B,tprod_comm,
    tprod_average h (average_invariant ρ B),tprod_comm]

theorem average_expand [Fintype G] (ρ : G →* Sq d) (A B : Sq d) :
    tprod A (average ρ B) = (∑ g, tprod A (pull (ρ g) B)) / Fintype.card G := by
  rw [average,tprod_scale,div_eq_inv_mul]
  simp only [tprod,Matrix.mul_sum,trace_sum,Complex.re_sum]

theorem pull_average [Fintype G] (ρ : G →* Sq d) (M A : Sq d) :
    pull M (average ρ A) = (Fintype.card G : ℝ)⁻¹ • ∑ g, pull M (pull (ρ g) A) := by
  rw [average,pull_scale]
  simp only [pull,Matrix.mul_sum,Matrix.sum_mul]

theorem average_pull [Fintype X] (ρ : G →* Sq d) {i : X →* G} {g : G}
    (hc : ∀ x, i x * g = g * i x) (A : Sq d) :
    average (ρ.comp i) (pull (ρ g) A) = pull (ρ g) (average (ρ.comp i) A) := by
  rw [pull_average,average]
  simp only [MonoidHom.comp_apply,← pull_mul,← map_mul,hc]

theorem commute_average [Fintype X] [Fintype Y] (ρ : G →* Sq d) {i : X →* G} {j : Y →* G}
    (hc : ∀ x y, i x * j y = j y * i x) (A : Sq d) :
    average (ρ.comp i) (average (ρ.comp j) A) =
      average (ρ.comp j) (average (ρ.comp i) A) := by
  simp only [average,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum,pull,
    Matrix.mul_sum,Matrix.sum_mul,MonoidHom.comp_apply]
  rw [smul_comm]
  congr 2
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  change pull (ρ (i x)) (pull (ρ (j y)) A) = pull (ρ (j y)) (pull (ρ (i x)) A)
  rw [← pull_mul,← pull_mul,← map_mul,← map_mul,hc]

theorem central_preserves [Fintype X] {ρ : G →* Sq d} {i : X →* G} {j : Y →* G}
    (hc : ∀ x y, i x * j y = j y * i x) {A : Sq d} (ha : Invariant (ρ.comp j) A) :
    Invariant (ρ.comp j) (average (ρ.comp i) A) := by
  intro y
  rw [MonoidHom.comp_apply,← average_pull _ (fun x => hc x y)]
  exact congrArg (average (ρ.comp i)) (ha y)

end BoundaryDomains.Forms
