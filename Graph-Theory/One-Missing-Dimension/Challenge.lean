import Statement
import Statement.Foundations.GameCoding.LiteratureGames
import Statement.Foundations.Oracle.JumpData
import Statement.Inverse.ScalarExtension.SquareCitation
import Statement.Foundations.Groups.GroupData
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# One Missing Dimension. Independent statements

Each name denotes a closed proposition. The solution in a separate Lean
environment proves that proposition under the same name. Only definitions
and imported mathematical vocabulary are needed to state the problems.
-/

noncomputable section
namespace PackingToRank

open BoundaryDomains BoundaryDomains.Program BoundaryDomains.Forms BoundaryDomains.Rounding
open Matrix Module IntermediateField
open scoped Matrix InnerProductSpace ComplexOrder

/-! ## Paper. Transfer -/

def transfer_iff_packing : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {m r : ℕ},
    HasRepresentation (transfer G) (Fintype.card V * r + m) r ↔ r ≤ packingRank G m

def transfer_dimensions : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {D r : ℕ} (_hr : 0 < r),
    HasRepresentation (transfer G) D r ↔
      ∃ m : ℕ, 0 < m ∧ D = Fintype.card V * r + m ∧ r ≤ packingRank G m

def transfer_dim_lower : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {D r : ℕ} (_hr : 0 < r)
    (_h : HasRepresentation (transfer G) D r),
    Fintype.card V * r + 1 ≤ D

def rankDimension_transfer : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] {r : ℕ} (G : SimpleGraph V) (_hr : 0 < r),
    rankDimension (transfer G) r = Fintype.card V * r + packingBudget G r

def transfer_ratio_lower : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {D r : ℕ} (_hr : 0 < r)
    (_h : HasRepresentation (transfer G) D r),
    Fintype.card V + (packingNumber G)⁻¹ ≤ (D : ℝ) / r

def xiF_transfer : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    xiF (transfer G) = Fintype.card V + (packingNumber G)⁻¹

def attained_transfer_iff : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    Attained (transfer G) ↔ PackingAttained G

def irrational_transfer_iff : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    Irrational (xiF (transfer G)) ↔ Irrational (packingNumber G)

/-! ## Paper. Profile -/

def seven_minimum : Prop :=
  ∀ (d : ℕ),
    IsLeast (sevenCosts d) ⌈lambda * d⌉₊

def quadratic_packing : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - lambda ∧
      (∀ d : ℕ, packingRank G (11 * d) + 11 * ⌈lambda * d⌉₊ = 11 * (Q * d)) ∧
      ∀ m : ℕ, packingRank G m + ⌈lambda * m⌉₊ ≤ Q * m

def irrational_profile : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - lambda ∧ 1 ≤ (Q : ℝ) - lambda ∧
      (∀ d : ℕ, packingRank G (11 * d) = 11 * (Q * d - ⌈lambda * d⌉₊)) ∧
      (∀ m : ℕ, packingRank G m + ⌈lambda * m⌉₊ ≤ Q * m) ∧
      Fintype.card (Vertex V) = 22 * Q + 1 ∧
      xiF (transfer G) = (↑(11 * Q : ℕ) : ℝ) + 1 / ((Q : ℝ) - lambda) ∧
      Irrational (xiF (transfer G))

/-! ## Paper. Irrational -/

def algebraic_family : Prop :=
  ∀ {x : ℝ} (_hx : 0 ≤ x) (_ha : IsAlgebraic ℚ x),
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 22 * Q + 1 ∧ 1 ≤ (Q : ℝ) - x ∧
      xiF H = (↑(11 * Q : ℕ) : ℝ) + 1 / ((Q : ℝ) - x)

def strict_of_irrational : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} (_hi : Irrational (xiF G)) {D r : ℕ} (_hr : 0 < r)
    (_h : HasRepresentation G D r),
    xiF G < (D : ℝ) / r

def not_attained_of_irrational : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} (_hi : Irrational (xiF G)),
    ¬ Attained G

def sqrt_two_example : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
    Fintype.card V = 11 * Q ∧ packingNumber G = Q - Real.sqrt 2 ∧
    1 ≤ (Q : ℝ) - Real.sqrt 2 ∧
    xiF (transfer G) = (↑(11 * Q : ℕ) : ℝ) + 1 / ((Q : ℝ) - Real.sqrt 2) ∧
    Irrational (xiF (transfer G)) ∧ ¬ Attained (transfer G)

def approximate : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {ε : ℝ} (_hε : 0 < ε),
    ∃ D r : ℕ, 0 < r ∧ HasRepresentation G D r ∧ (D : ℝ) / r < xiF G + ε

def irrational_example : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 22 * Q + 1 ∧ 1 ≤ (Q : ℝ) - lambda ∧
      xiF H = (↑(11 * Q : ℕ) : ℝ) + 1 / ((Q : ℝ) - lambda) ∧
      Irrational (xiF H) ∧ ¬ Attained H ∧
      ∀ D r : ℕ, 0 < r → HasRepresentation H D r → xiF H < (D : ℝ) / r

def counterexample : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      Irrational (xiF G) ∧ ¬ Attained G

def not_always_rational : Prop :=
  ¬ (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      ∃ q : ℚ, xiF G = q)

def not_always_attained : Prop :=
  ¬ (∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), Attained G)

/-! ## Paper. Budget -/

def rankBudget_le : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {D r : ℕ} {ε : ℝ} (_hr : 0 < r) (_h : HasRepresentation G D r)
    (_he : (D : ℝ) / r ≤ xiF G + ε),
    rankBudget G ε ≤ r

def dimBudget_le : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {D r : ℕ} {ε : ℝ} (_hr : 0 < r) (_h : HasRepresentation G D r)
    (_he : (D : ℝ) / r ≤ xiF G + ε),
    dimBudget G ε ≤ D

def rankBudget_spec : Prop :=
  ∀ {V : Type*} {ε : ℝ} [Fintype V] (G : SimpleGraph V) (_hε : 0 < ε),
    0 < rankBudget G ε ∧
      (rankDimension G (rankBudget G ε) : ℝ) / rankBudget G ε ≤ xiF G + ε

def dimBudget_spec : Prop :=
  ∀ {V : Type*} {ε : ℝ} [Fintype V] (G : SimpleGraph V) (_hε : 0 < ε),
    ∃ r : ℕ, 0 < r ∧ HasRepresentation G (dimBudget G ε) r ∧
      (dimBudget G ε : ℝ) / r ≤ xiF G + ε

def rankBudget_le_dimBudget : Prop :=
  ∀ {V : Type*} {ε : ℝ} [Fintype V] [Nonempty V] (G : SimpleGraph V) (_hε : 0 < ε),
    rankBudget G ε ≤ dimBudget G ε

def transfer_gap : Prop :=
  ∀ {V : Type*} {r : ℕ} [Fintype V] [Nonempty V] (G : SimpleGraph V) (m : ℕ) (_hr : 0 < r),
    (((Fintype.card V * r + m : ℕ) : ℝ) / r - xiF (transfer G)) * (packingNumber G * r) =
      packingNumber G * m - r

def transfer_error_iff : Prop :=
  ∀ {V : Type*} {r : ℕ} {ε : ℝ} [Fintype V] [Nonempty V] (G : SimpleGraph V) (m : ℕ) (_hr : 0 < r),
    ((Fintype.card V * r + m : ℕ) : ℝ) / r ≤ xiF (transfer G) + ε ↔
      packingNumber G * m - r ≤ ε * (packingNumber G * r)

def transfer_residual_le : Prop :=
  ∀ {V : Type*} {r : ℕ} {ε : ℝ} [Fintype V] [Nonempty V] (G : SimpleGraph V) (m : ℕ)
    (_hr : 0 < r) (_h₁ : ε ≤ 1)
    (_he : ((Fintype.card V * r + m : ℕ) : ℝ) / r ≤ xiF (transfer G) + ε),
    m ≤ 2*r

def rankBudget_residual : Prop :=
  ∀ {V : Type*} {ε : ℝ} [Fintype V] [Nonempty V] (G : SimpleGraph V) (_hε : 0 < ε) (_h₁ : ε ≤ 1),
    let r := rankBudget (transfer G) ε
    ∃ m : ℕ, 0 < m ∧ r ≤ packingRank G m ∧ m ≤ 2*r ∧
      packingNumber G * m - r ≤ ε * (packingNumber G * r)

def dimBudget_of_loss : Prop :=
  ∀ {V : Type*} {m : ℕ} {ε : ℝ} [Fintype V] [Nonempty V] (G : SimpleGraph V) (_hε : 0 < ε)
    (_hm : 0 < m) (_hl : packingNumber G * m - packingRank G m ≤ ε * m),
    dimBudget (transfer G) ε ≤ (Fintype.card V ^ 2 + 1) * m

/-! ## Paper. Scales -/

def reciprocal_scale : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (_hl : ∀ m : ℕ, 0 < m → 1 ≤ packingNumber G * m - packingRank G m)
    (_hu : ∀ d : ℕ, 0 < d → packingNumber G * (↑(11*d : ℕ) : ℝ) - packingRank G (11*d) ≤ 22),
    BudgetBounds (transfer G) id (packingNumber G)⁻¹ (↑(Fintype.card V ^ 2 + 1 : ℕ) * 44)

def quadratic_scale : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (Q : ℕ)
    (_hp : packingNumber G = Q - lambda)
    (_he : ∀ d : ℕ, packingRank G (11 * d) + 11 * ⌈lambda * d⌉₊ = 11 * (Q * d)),
    BudgetBounds (transfer G) Real.sqrt (Real.sqrt (1 / (32 * packingNumber G)))
      (↑(Fintype.card V ^ 2 + 1 : ℕ) * 616)

/-! ## Paper. Rational -/

def rational_packing : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (C : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber C = Q ∧
      (∀ d : ℕ, 0 < d → packingRank C (11 * d) + 11 = 11 * (Q * d)) ∧
      ∀ m : ℕ, 0 < m → packingRank C m + 1 ≤ Q * m

def rational_unattained : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V) (Q : ℕ),
      0 < Q ∧ Fintype.card V = 22 * Q + 1 ∧
      xiF H = (↑(11 * Q : ℕ) : ℝ) + 1 / (Q : ℝ) ∧
      (∃ q : ℚ, xiF H = q) ∧ ¬ Attained H ∧ BudgetScale H id

/-! ## Paper. Rates -/

def quadratic_budgets : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - lambda ∧
      (∀ d : ℕ, packingRank G (11 * d) + 11 * ⌈lambda * d⌉₊ = 11 * (Q * d)) ∧
      Irrational (xiF (transfer G)) ∧ ¬ Attained (transfer G) ∧
      BudgetScale (transfer G) Real.sqrt

def two_speeds : Prop :=
  ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (_ : Nonempty V) (_ : Nonempty W)
      (H : SimpleGraph V) (K : SimpleGraph W),
      Fintype.card V = Fintype.card W ∧ xiF H = xiF K ∧ Irrational (xiF H) ∧
      BudgetScale H Real.sqrt ∧ BudgetScale K id

/-! ## Paper. Degree -/

def algebraic_field : Prop :=
  ∀ {x : ℝ} (_hx : 0 ≤ x) (_ha : IsAlgebraic ℚ x),
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V),
      IsAlgebraic ℚ (xiF H) ∧ ℚ⟮xiF H⟯ = ℚ⟮x⟯ ∧
      (minpoly ℚ (xiF H)).natDegree = (minpoly ℚ x).natDegree

def every_degree : Prop :=
  ∀ {k : ℕ} (_hk : 0 < k),
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V),
      IsAlgebraic ℚ (xiF H) ∧ (minpoly ℚ (xiF H)).natDegree = k

def prescribed_degree : Prop :=
  ∀ {k : ℕ} (_hk : 2 ≤ k),
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (H : SimpleGraph V),
      IsAlgebraic ℚ (xiF H) ∧ (minpoly ℚ (xiF H)).natDegree = k ∧
      Irrational (xiF H) ∧ ¬ Attained H

/-! ## Auxiliary results. Packing -/

def HasRepresentation.rank_le : Prop :=
  ∀ {V : Type*} [Nonempty V] {G : SimpleGraph V} {D r : ℕ} (_h : HasRepresentation G D r),
    r ≤ D

def ratios_bddBelow : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V),
    BddBelow (ratios G)

def HasRepresentation.rank_bound : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {D r : ℕ} (_h : HasRepresentation G D r) (_hr : 0 < r),
    xiF G ≤ (D : ℝ) / r

def dim_space : Prop :=
  ∀ (d : ℕ),
    finrank ℂ (Space d) = d

def dim_imageSpace : Prop :=
  ∀ {d : ℕ} (A : Square d),
    finrank ℂ (imageSpace A) = A.rank

def imageSpace_packing : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {d : ℕ} {P : Table V d} (_h : Fits .complex G.Adj 0 P),
    IsPacking G (fun v => imageSpace (P v))

def lin_projection : Prop :=
  ∀ {d : ℕ} (U : Submodule ℂ (Space d)),
    toEuclideanLin (projection U) = U.starProjection.toLinearMap

def rank_projection : Prop :=
  ∀ {d : ℕ} (U : Submodule ℂ (Space d)),
    (projection U).rank = finrank ℂ U

def projection_fits : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {d : ℕ} {U : V → Submodule ℂ (Space d)} (_h : IsPacking G U),
    Fits .complex G.Adj 0 (fun v => projection (U v))

def hasRepresentation_iff_fits : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {d r : ℕ},
    HasRepresentation G d r ↔ ∃ P : Table V d,
      Fits .complex G.Adj 0 P ∧ ∀ v, (P v).rank = r

def hasRepresentation_iff_subspaces : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {d r : ℕ},
    HasRepresentation G d r ↔ ∃ U : V → Submodule ℂ (Space d),
      IsPacking G U ∧ ∀ v, finrank ℂ (U v) = r

def le_packingRank_iff : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {d r : ℕ} [Fintype V],
    r ≤ packingRank G d ↔ ∃ U : V → Submodule ℂ (Space d),
      IsPacking G U ∧ r ≤ ∑ v, finrank ℂ (U v)

/-! ## Auxiliary results. Geometry -/

def dim_sup_ortho : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {U W : Submodule ℂ E} (_h : U ⟂ W),
    finrank ℂ (U ⊔ W : Submodule ℂ E) = finrank ℂ U + finrank ℂ W

def exists_piece : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}
    (U : Submodule ℂ E) (_h : r ≤ finrank ℂ U),
    ∃ W : Submodule ℂ E, W ≤ U ∧ finrank ℂ W = r

def dim_iSup_ortho : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {V : Type*}
    [Fintype V] {B : V → Submodule ℂ E} (_h : Pairwise fun i j => B i ⟂ B j),
    finrank ℂ ↥(⨆ i, B i) = ∑ i, finrank ℂ (B i)

def dim_blocks : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {V : Type*}
    {r : ℕ} [Fintype V] {B : V → Submodule ℂ E} (_h : Pairwise fun i j => B i ⟂ B j)
    (_hr : ∀ i, finrank ℂ (B i) = r),
    finrank ℂ ↥(⨆ i, B i) = Fintype.card V * r

def exists_blocks : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {V : Type*}
    {r : ℕ} [Fintype V] (_h : Fintype.card V * r ≤ finrank ℂ E),
    ∃ B : V → Submodule ℂ E, (∀ i, finrank ℂ (B i) = r) ∧
      Pairwise fun i j => B i ⟂ B j

/-! ## Auxiliary results. Spaces -/

def transfer_card : Prop :=
  ∀ (V : Type*) [Fintype V],
    Fintype.card (Vertex V) = 2 * Fintype.card V + 1

def transfer_iff_spaces : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {D r : ℕ},
    HasRepresentation (transfer G) D r ↔
    ∃ (B X : V → Submodule ℂ (Space D)) (C : Submodule ℂ (Space D)),
      (∀ i, finrank ℂ (B i) = r) ∧ (∀ i, finrank ℂ (X i) = r) ∧ finrank ℂ C = r ∧
      (Pairwise fun i j => B i ⟂ B j) ∧ IsPacking G X ∧
      (∀ ⦃i j⦄, i ≠ j → X i ⟂ B j) ∧ ∀ i, X i ⟂ C

def le_packingRank_iff_inside : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {r m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype V] (R : Submodule ℂ E)
    (_hd : finrank ℂ R = m),
    r ≤ packingRank G m ↔ ∃ U : V → Submodule ℂ E, (∀ i, U i ≤ R) ∧
      IsPacking G U ∧ r ≤ ∑ i, finrank ℂ (U i)

def trivial_representation : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ),
    HasRepresentation G (Fintype.card V * r) r

/-! ## Auxiliary results. Construct -/

def representation_of_packing : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {r m : ℕ} [Fintype V] (_hr : r ≤ packingRank G m),
    HasRepresentation (transfer G) (Fintype.card V * r + m) r

/-! ## Auxiliary results. Extract -/

def add_unused : Prop :=
  ∀ {V : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : SimpleGraph V} [Fintype V] [Nonempty V] {U : V → Submodule ℂ E} {T R : Submodule ℂ E}
    (_hu : IsPacking G U) (_hur : ∀ i, U i ≤ R) (_ht : T ≤ R) (_ho : ∀ i, U i ⟂ T),
    (∑ i, finrank ℂ (U i)) + finrank ℂ T ≤ packingRank G (finrank ℂ R)

def packing_of_representation : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {D r : ℕ} [Fintype V] [Nonempty V]
    (_h : HasRepresentation (transfer G) D r),
    ∃ m : ℕ, D = Fintype.card V * r + m ∧ r ≤ packingRank G m

/-! ## Auxiliary results. Extrema -/

def packingRank_le : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ),
    packingRank G m ≤ Fintype.card V * m

def packingRank_zero : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    packingRank G 0 = 0

def packingRatio_le : Prop :=
  ∀ {V : Type*} [Fintype V] {m : ℕ} (G : SimpleGraph V) (_hm : 0 < m),
    (packingRank G m : ℝ) / m ≤ packingNumber G

def packingNumber_le : Prop :=
  ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {a : ℝ}
    (_h : ∀ m : ℕ, 0 < m → (packingRank G m : ℝ) / m ≤ a),
    packingNumber G ≤ a

def packingNumber_eq_sSup : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    packingNumber G = sSup {x : ℝ | ∃ m : ℕ, 0 < m ∧ (packingRank G m : ℝ) / m = x}

def packingNumber_le_card : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    packingNumber G ≤ Fintype.card V

def rankDimension_spec : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ),
    HasRepresentation G (rankDimension G r) r

def HasRepresentation.minimal : Prop :=
  ∀ {V : Type*} {G : SimpleGraph V} {D r : ℕ} (_h : HasRepresentation G D r),
    rankDimension G r ≤ D

def rankDimension_le : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ),
    rankDimension G r ≤ Fintype.card V * r

def ratios_nonempty : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    (ratios G).Nonempty

def le_xiF : Prop :=
  ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {a : ℝ}
    (_h : ∀ D r : ℕ, 0 < r → HasRepresentation G D r → a ≤ (D : ℝ) / r),
    a ≤ xiF G

def xiF_eq_sInf : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    xiF G = sInf {x : ℝ | ∃ r : ℕ, 0 < r ∧ (rankDimension G r : ℝ) / r = x}

def attained_iff_minimum : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    Attained G ↔ ∃ r : ℕ, 0 < r ∧ (rankDimension G r : ℝ) / r = xiF G

def dim_le_packingRank : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (m : ℕ),
    m ≤ packingRank G m

def one_le_packingNumber : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    1 ≤ packingNumber G

def packingNumber_pos : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    0 < packingNumber G

def packingBudget_spec : Prop :=
  ∀ {V : Type*} [Fintype V] {r : ℕ} [Nonempty V] (G : SimpleGraph V) (_hr : 0 < r),
    0 < packingBudget G r ∧ r ≤ packingRank G (packingBudget G r)

def one_le_xiF : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
    1 ≤ xiF G

/-! ## Auxiliary results. Compilation -/

def compile_packing : Prop :=
  ∀ {I J : Type} [Fintype J] (L : J → Program.Expr I),
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧
      packingNumber G = Q - Program.best .complex L 0 ∧
      ∀ d : ℕ, 0 < d → (packingRank G (11 * d) : ℝ) / (↑(11 * d : ℕ)) =
        Q - Program.price .complex L d 0

def algebraic_packing : Prop :=
  ∀ {x : ℝ} (_hx : 0 ≤ x) (_ha : IsAlgebraic ℚ x),
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - x

/-! ## Auxiliary results. Effects -/

def effect_as_defect : Prop :=
  ∀ {d : ℕ} {A : Square d} (_h : Effect A),
    ∃ U : Square d, U ∈ unitary (Square d) ∧ defect U = A

def five_defects : Prop :=
  ∀ {x : ℝ} (d : ℕ) (_hl : 2 ≤ x) (_hr : x ≤ 3),
    ∃ U : Fin 5 → Square d, (∀ i, U i ∈ unitary (Square d)) ∧
      (∑ i, defect (U i)) = (x : ℂ) • (1 : Square d) ∧
      (∑ i, (defect (U i)).rank) = ⌈x * d⌉₊

def shared_witness : Prop :=
  ∀ {x : ℝ} (a : IntervalTest) (_hi : (a.lo : ℝ) < x ∧ x < a.hi)
    (_hp : Polynomial.aeval x a.poly ∈ Set.Icc (0 : ℝ) 1) (_hl : 2 ≤ x) (_hr : x ≤ 3) (d : ℕ),
    ∃ X : Table SharedVar d, Feasible .complex X ∧
      numerator (shared a) 0 X = ⌈x * d⌉₊

def shared_price_exact : Prop :=
  ∀ {x : ℝ} (a : IntervalTest) (_ha : Isolates a x) (_hl : 2 ≤ x) (_hr : x ≤ 3) (d : ℕ),
    price .complex (shared a) d 0 = (⌈x * d⌉₊ : ℝ) / d

/-! ## Auxiliary results. Ceiling -/

def packingRank_multiple : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (k m : ℕ),
    k * packingRank G m ≤ packingRank G (k * m)

def best_of_ceiling : Prop :=
  ∀ {x : ℝ} {I J : Type} [Fintype J] (L : J → Program.Expr I) (_hx : 0 ≤ x)
    (_h : ∀ d : ℕ, 0 < d → price .complex L d 0 = (⌈x * d⌉₊ : ℝ) / d),
    best .complex L 0 = x

def compile_numerator : Prop :=
  ∀ {x : ℝ} {I J : Type} [Fintype J] (L : J → Program.Expr I) (c : ℕ → ℕ)
    (_hb : best .complex L 0 = x) (_h : ∀ d : ℕ, 0 < d → price .complex L d 0 = (c d : ℝ) / d),
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - x ∧
      (∀ d : ℕ, 0 < d → packingRank G (11 * d) + 11 * c d = 11 * (Q * d)) ∧
      ∀ m : ℕ, 0 < m → packingRank G m + c m ≤ Q * m

def compile_ceiling : Prop :=
  ∀ {x : ℝ} {I J : Type} [Fintype J] (L : J → Program.Expr I) (_hx : 0 ≤ x)
    (_h : ∀ d : ℕ, 0 < d → price .complex L d 0 = (⌈x * d⌉₊ : ℝ) / d),
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - x ∧
      (∀ d : ℕ, packingRank G (11 * d) + 11 * ⌈x * d⌉₊ = 11 * (Q * d)) ∧
      ∀ m : ℕ, packingRank G m + ⌈x * m⌉₊ ≤ Q * m

def algebraic_ceiling : Prop :=
  ∀ {x : ℝ} (_ha : IsAlgebraic ℚ x) (_hl : 2 ≤ x) (_hr : x < 3),
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (Q : ℕ),
      Fintype.card V = 11 * Q ∧ packingNumber G = Q - x ∧
      (∀ d : ℕ, packingRank G (11 * d) + 11 * ⌈x * d⌉₊ = 11 * (Q * d)) ∧
      ∀ m : ℕ, packingRank G m + ⌈x * m⌉₊ ≤ Q * m

/-! ## Auxiliary results. Quadratic -/

def lambda_interval : Prop :=
  2 < lambda ∧ lambda < 5/2

def lambda_irrational : Prop :=
  Irrational lambda

def quadratic_value : Prop :=
  ∀ (b : ℚ) (z : ℝ),
    Polynomial.aeval z (quadraticTest b).poly = 1 / 4 * (2 - (10 - 4 * z)^2)

def quadratic_center : Prop :=
  ∀ {d : ℕ} (X : Table SharedVar d),
    eval X (centralTest (quadraticTest 3)) =
      (2 : ℂ) • (1 : Square d) + defect (X (.inr false))

def quadratic_spectrum : Prop :=
  ∀ {d : ℕ} {X : Table SharedVar d} (_hX : Feasible .complex X),
    ∃ (U : Frame d) (z : Fin d → ℝ),
      eval X (centralTest (quadraticTest 3)) = resolve U z ∧
        ∀ k, 2 ≤ z k ∧ z k ≤ 3

def quadratic_lower : Prop :=
  ∀ {d : ℕ} {X : Table SharedVar d} (_hX : Feasible .complex X),
    lambda * d ≤ numerator (shared (quadraticTest 3)) 0 X

def quadratic_witness : Prop :=
  ∀ (d : ℕ),
    ∃ X : Table SharedVar d, Feasible .complex X ∧
      numerator (shared (quadraticTest 3)) 0 X = ⌈lambda * d⌉₊

def quadratic_price : Prop :=
  ∀ (d : ℕ),
    price .complex (shared (quadraticTest 3)) d 0 = (⌈lambda * d⌉₊ : ℝ) / d

/-! ## Auxiliary results. Seven -/

def site_rank : Prop :=
  ∀ {d : ℕ} {T : Square d} (_h : T ∈ unitary (Square d)),
    (defect T).rank = (1 - T).rank

def residual_rank : Prop :=
  ∀ {d : ℕ} {X : Table SharedVar d} (_hX : Feasible .complex X),
    (eval X (plug (quadraticTest 3).poly (centralTest (quadraticTest 3))) -
        defect (X (.inr true))).rank =
      ((X (.inr false) + (X (.inr false))ᴴ)^2 - X (.inr true) - (X (.inr true))ᴴ).rank

def sum_rank : Prop :=
  ∀ {d : ℕ} (X : Table SharedVar d),
    ((∑ i : Fin 5, defect (X (.inl i))) - eval X (centralTest (quadraticTest 3))).rank =
      (X (.inr false) + (X (.inr false))ᴴ -
        ∑ i : Fin 5, (X (.inl i) + (X (.inl i))ᴴ)).rank

def seven_charge : Prop :=
  ∀ {d : ℕ} {X : Table SharedVar d} (_hX : Feasible .complex X),
    numerator (shared (quadraticTest 3)) 0 X =
      sevenCost (fun i => X (.inl i)) (X (.inr false)) (X (.inr true))

/-! ## Auxiliary results. Obstruction -/

def no_torsion_half : Prop :=
  ∀ {t : ℂ} (_ht : 2 * (t + t⁻¹) = 1) {a : ℕ} (_ha : 0 < a),
    t^a ≠ 1

def twist_obstruction : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (T S U V : End ℂ E) (_hs : S ∘ₗ T = LinearMap.id) (_hu : Function.Injective U)
    (_hv : Function.Injective V) (_h₁ : (2 : ℂ) • (T + S) = LinearMap.id) (_h₂ : U ∘ₗ T = T ∘ₗ U)
    (_h₃ : V ∘ₗ T = T ∘ₗ V) (_h₄ : U ∘ₗ V = (T ∘ₗ V) ∘ₗ U),
    False

/-! ## Auxiliary results. Twist -/

def twist_lower : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d) {T U V : Square d} (_ht : T ∈ unitary (Square d))
    (_hu : U ∈ unitary (Square d)) (_hv : V ∈ unitary (Square d)),
    1 ≤ twistCost T U V

def twist_witness : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d),
    1 ∈ twistCosts d

/-! ## Auxiliary results. TwistProgram -/

def twist_charge : Prop :=
  ∀ {d : ℕ} (X : Table (Fin 3) d),
    numerator twistProgram 0 X = twistCost (X 0) (X 1) (X 2)

def twist_charges : Prop :=
  ∀ (d : ℕ),
    charges .complex twistProgram d 0 = twistCosts d

def twist_minimum : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d),
    IsLeast (twistCosts d) 1

def twist_price : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d),
    price .complex twistProgram d 0 = 1 / (d : ℝ)

def twist_best : Prop :=
  best .complex twistProgram 0 = 0

/-! ## Auxiliary results. Pell -/

def sqrt_separation : Prop :=
  ∀ {m : ℕ} (_hm : 0 < m) (p : ℤ) (_hp : (p : ℝ) < Real.sqrt 2 * m),
    1 ≤ 4 * (m : ℝ) * (Real.sqrt 2 * m - p)

def quadratic_separation : Prop :=
  ∀ {Q r m : ℕ} (_hm : 0 < m) (_hr : (r : ℝ) ≤ (Q - lambda) * m),
    1 ≤ 16 * (m : ℝ) * ((Q - lambda) * m - r)

def pell_window : Prop :=
  ∀ (N : ℕ) (_hN : 0 < N),
    ∃ p q : ℕ, N ≤ q ∧ q ≤ 7*N ∧ p^2 + 1 = 2*q^2

def ceiling_window : Prop :=
  ∀ (N : ℕ) (_hN : 0 < N),
    ∃ p q : ℕ, 0 < p ∧ N ≤ q ∧ q ≤ 7*N ∧ p^2 + 1 = 2*q^2 ∧
      (q : ℝ) * (⌈lambda * (↑(4*q : ℕ) : ℝ)⌉₊ - lambda * (↑(4*q : ℕ) : ℝ)) ≤ 1

/-! ## Auxiliary results. Union -/

def packingRank_union : Prop :=
  ∀ {V : Type} {W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ),
    packingRank (G ⊕g H) m = packingRank G m + packingRank H m

def packingNumber_union : Prop :=
  ∀ {V : Type} {W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    packingNumber (G ⊕g H) = packingNumber G + packingNumber H

def packingRank_complete : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (m : ℕ),
    packingRank (⊤ : SimpleGraph V) m = m

def clique_padding : Prop :=
  ∀ (Q : ℕ),
    ∃ (V : Type) (_ : Fintype V) (C : SimpleGraph V), Fintype.card V = 11 * Q ∧
      packingNumber C = Q ∧ ∀ m : ℕ, packingRank C m = Q * m

/-! ## Auxiliary results. Degree -/

open Polynomial

def irreducible_radical : Prop :=
  ∀ {k : ℕ} (_hk : 0 < k),
    Irreducible (X^k - C (2 : ℚ))

def radical_degree : Prop :=
  ∀ {k : ℕ} (_hk : 0 < k),
    let x := (2 : ℝ) ^ (k : ℝ)⁻¹
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree = k

def endpoint_field : Prop :=
  ∀ (n Q : ℕ) (x : ℝ),
    ℚ⟮(n : ℝ) + ((Q : ℝ) - x)⁻¹⟯ = ℚ⟮x⟯

def degree_of_field_eq : Prop :=
  ∀ {x y : ℝ} (_hx : IsAlgebraic ℚ x) (_hy : IsAlgebraic ℚ y) (_h : ℚ⟮x⟯ = ℚ⟮y⟯),
    (minpoly ℚ x).natDegree = (minpoly ℚ y).natDegree

def irrational_of_degree : Prop :=
  ∀ {x : ℝ} (_hx : IsAlgebraic ℚ x) (_hk : 1 < (minpoly ℚ x).natDegree),
    Irrational x

end PackingToRank
end

/-! ## Strides that occur in more than one construction -/

noncomputable section
namespace PackingToRank

def reciprocal_scale_at : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (w : ℕ) (_hw : 0 < w)
    (_hl : ∀ m : ℕ, 0 < m → 1 ≤ packingNumber G * m - packingRank G m)
    (_hu : ∀ d : ℕ, 0 < d → packingNumber G * (↑(w*d : ℕ) : ℝ) - packingRank G (w*d) ≤ 2*w),
    BudgetBounds (transfer G) id (packingNumber G)⁻¹ (↑(Fintype.card V ^ 2 + 1 : ℕ) * (4*w))

def quadratic_scale_at : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (w : ℕ) (_hw : 0 < w)
    (Q : ℕ) (_hp : packingNumber G = Q - lambda)
    (_he : ∀ d : ℕ, packingRank G (w*d) + w * ⌈lambda*d⌉₊ = w * (Q*d)),
    BudgetBounds (transfer G) Real.sqrt (Real.sqrt (1 / (32 * packingNumber G)))
      (↑(Fintype.card V ^ 2 + 1 : ℕ) * (56*w))

end PackingToRank

/-! ## The two concrete lists and their sizes -/

namespace Fifteen
open PackingToRank
set_option synthInstance.maxSize 2048

def card_ref : Prop := Fintype.card Ref = 105
def card_triangle : Prop := Fintype.card Triangle = 91
def seven_copies : Prop := Fintype.card (Copy seven) = 23
def twist_copies : Prop := Fintype.card (Copy twist) = 17
def seven_weights : Prop := weights seven = 15
def twist_weights : Prop := weights twist = 4
def seven_counts : Prop := Fintype.card (Main seven) = 135 ∧ Fintype.card (Test seven) = 121
def twist_counts : Prop := Fintype.card (Main twist) = 125 ∧ Fintype.card (Test twist) = 112
def seven_panels : Prop := panels seven = 9267
def twist_panels : Prop := panels twist = 8578
def seven_Q : Prop := Q seven B = 9267000000000015
def twist_Q : Prop := Q twist B = 8578000000000004
def raw_seven : Prop := Fintype.card (Label seven) = 38417
def order_G : Prop := Fintype.card (Vertex seven B) = 139005000000000225
def order_C : Prop := Fintype.card (Vertex twist B) = 128670000000000060

def labels_card : Prop :=
  ∀ {X I : Type} (P : I → Formula X) [Fintype X] [Fintype I],
    Fintype.card (Label P) =
      15 + 20 * Fintype.card (Main P) + 295 * Fintype.card (Test P) + Fintype.card I

def stubs_card : Prop :=
  ∀ {X I : Type} (P : I → Formula X) [Fintype X] [Fintype I],
    Fintype.card (Stub P) = 15 * panels P

def vertex_card : Prop :=
  ∀ {X I : Type} (P : I → Formula X) [Fintype X] [Fintype I] (b : ℕ),
    Fintype.card (Vertex P b) = 15 * Q P b

def seven_equivalence : Prop := ∀ d : ℕ, costs seven d = sevenCosts d
def twist_equivalence : Prop := ∀ d : ℕ, costs twist d = twistCosts d

def exact_profile : Prop :=
  ∀ {I X : Type} [Fintype I] [Fintype X] (P : I → Formula X) (b : ℕ)
    (_hb : 15 * weights P * 114179 < b) (d : ℕ),
    packingRank (graph P b) (15*d) + 15*sInf (costs P d) = 15 * (Q P b * d)

def constants : Prop :=
  93 + 15*93 = (1488 : ℕ) ∧ 93 + 44 + 93 + 4 + 1 = (235 : ℕ) ∧
  1488 + 3*235 = (2193 : ℕ) ∧ 235 + 2193 = (2428 : ℕ) ∧
  1488 + 2*235 + 2*2428 = (6814 : ℕ) ∧ 235 + 6814 = (7049 : ℕ) ∧
  1488 + 11*2428 = (28196 : ℕ) ∧ 15*93 + 12*7049 + 28196 = (114179 : ℕ) ∧
  15 * weights seven * 114179 = 25690275 ∧ B - 15 * weights seven * 114179 = 999974309725

def charge_G : Prop := 15 * weights seven * 114179 < B
def charge_C : Prop := 15 * weights twist * 114179 < B

def exact_G : Prop :=
  ∀ d, packingRank G (15*d) + 15 * ⌈lambda*d⌉₊ = 15 * (Q seven B * d)

def exact_C : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d), packingRank C (15*d) + 15 = 15 * (Q twist B * d)

def bound_G : Prop := ∀ m, packingRank G m + ⌈lambda*m⌉₊ ≤ Q seven B * m

def bound_C : Prop := ∀ {m : ℕ} (_hm : 0 < m), packingRank C m + 1 ≤ Q twist B * m

def endpoint : Prop :=
  ∀ {V : Type} [Fintype V] (H : SimpleGraph V) (a : ℝ)
    (_hu : ∀ m : ℕ, 0 < m → (packingRank H m : ℝ) ≤ a*m)
    (_hl : ∀ d : ℕ, 0 < d → 15*(a*d) ≤ packingRank H (15*d) + (15 : ℝ)),
    packingNumber H = a

def number_G : Prop := packingNumber G = (Q seven B : ℝ) - lambda
def number_C : Prop := packingNumber C = Q twist B

def strict_G : Prop :=
  ∀ {m : ℕ} (_hm : 0 < m), (packingRank G m : ℝ)/m < (Q seven B : ℝ) - lambda

def loss_G : Prop :=
  ∀ {d : ℕ} (_hd : 0 < d),
    packingNumber G - (packingRank G (15*d) : ℝ)/(↑(15*d : ℕ) : ℝ) =
      ((⌈lambda*d⌉₊ : ℝ) - lambda*d)/d ∧
    0 < ((⌈lambda*d⌉₊ : ℝ) - lambda*d)/d ∧ ((⌈lambda*d⌉₊ : ℝ) - lambda*d)/d < 1/d

def specified_graph : Prop :=
  Fintype.card (Label seven) = 38417 ∧ panels seven = 9267 ∧ Q seven B = 9267000000000015 ∧
  Fintype.card (Vertex seven B) = 139005000000000225 ∧
  Fintype.card (PackingToRank.Vertex (Vertex seven B)) = 278010000000000451 ∧
  (∀ d, packingRank G (15*d) + 15 * ⌈lambda * d⌉₊ = 15 * (Q seven B * d)) ∧
  (∀ m, packingRank G m + ⌈lambda * m⌉₊ ≤ Q seven B * m) ∧
  packingNumber G = Q seven B - lambda ∧
  xiF (transfer G) = 139005000000000225 + 1 / ((9267000000000015 : ℝ) - lambda) ∧
  Irrational (xiF (transfer G)) ∧ ¬ Attained (transfer G)

def specified_twist : Prop :=
  panels twist = 8578 ∧ Q twist B = 8578000000000004 ∧
  Fintype.card (Vertex twist B) = 128670000000000060 ∧
  Fintype.card (PackingToRank.Vertex (Vertex twist B)) = 257340000000000121 ∧
  (∀ d, 0 < d → packingRank C (15*d) + 15 = 15 * (Q twist B * d)) ∧
  (∀ m, 0 < m → packingRank C m + 1 ≤ Q twist B * m) ∧
  packingNumber C = Q twist B ∧
  xiF (transfer C) = 128670000000000060 + 1 / (8578000000000004 : ℝ) ∧
  (∃ x : ℚ, xiF (transfer C) = x) ∧ ¬ Attained (transfer C)

def padding_rank : Prop := ∀ q m, packingRank (padding q) m = q*m
def padding_number : Prop := ∀ q, packingNumber (padding q) = q

def bounds_G : Prop :=
  BudgetBounds (transfer G) Real.sqrt (Real.sqrt (1 / (32 * packingNumber G)))
    (↑(Fintype.card (Vertex seven B) ^ 2 + 1 : ℕ) * 840)

def bounds_C : Prop :=
  BudgetBounds (transfer C) id (packingNumber C)⁻¹
    (↑(Fintype.card (Vertex twist B) ^ 2 + 1 : ℕ) * 60)

def same_size : Prop := Fintype.card V₀ = Fintype.card V₁

def fast_number : Prop := packingNumber (G ⊕g padding (Q twist B)) =
    (↑(Q seven B + Q twist B : ℕ) : ℝ) - lambda

def fast_profile : Prop :=
  ∀ d, packingRank (G ⊕g padding (Q twist B)) (15*d) + 15*⌈lambda*d⌉₊ =
    15*((Q seven B + Q twist B)*d)

def different_budgets : Prop :=
  Fintype.card (PackingToRank.Vertex V₀) = Fintype.card (PackingToRank.Vertex V₁) ∧
  xiF H₀ = xiF H₁ ∧ Irrational (xiF H₀) ∧ BudgetScale H₀ Real.sqrt ∧ BudgetScale H₁ id

end Fifteen

set_option synthInstance.maxSize 2048

/-! ## One graph and four choices of model -/

namespace TreeRank

universe u
open Filter
open PackingToRank (transfer Vertex)
open scoped Topology

def proj_complex : Prop :=
  ∀ {V : Type} (H : SimpleGraph V), Proj ℂ H = PackingToRank.HasRepresentation H

def order_grows : Prop := StrictMono order

def order_ge : Prop := ∀ k, 8 ≤ order k

def common_pos : Prop := ∀ k, 0 < common k

def common_spec : Prop := ∀ k, common k + 8 = 1118 * order k

def common_grows : Prop := StrictMono common

namespace Binary

def name_count : Prop := Fintype.card Name = 41

def law_count : Prop := Fintype.card Law = 38

def rel_count : Prop := Fintype.card Rel = 23

def signal_count : Prop := Fintype.card (Signals Name Rel) = 613

def gate_count : Prop := Fintype.card (Gates Name Law Rel) = 504

def group_count : Prop := Fintype.card Grp = 1118

def vertex_count : Prop := Fintype.card Vtx = 3244

def graph_order : Prop := Fintype.card (Vertex Vtx) = 6489

def graph_compl : Prop := graphᶜ = transfer board.graph

def card_ambient : Prop := ∀ k, Fintype.card (Ambient k) = order k

def algebraic_bound : Prop :=
  ∀ {K : Type u} [Field K] {D r : ℕ}, 0 < r → Algebraic K (transfer board.graph) D r →
    ∃ m : ℕ, D = 3244*r + m ∧ r < 1118*m ∧
      ((2 : K) = 0 → m ≤ 59 * (1118*m - r))

def projective_bound : Prop :=
  ∀ {K : Type u} [Field K] {D r : ℕ} [StarRing K], 0 < r → Proj K graphᶜ D r →
    ∃ m : ℕ, D = 3244*r + m ∧ r < 1118*m

def fitting_bound : Prop :=
  ∀ {K : Type u} [Field K] {D r : ℕ}, 0 < r → Fit K graph D r →
    ∃ m : ℕ, D = 3244*r + m ∧ r < 1118*m ∧
      ((2 : K) = 0 → m ≤ 59 * (1118*m - r))

def minimal_budget : Prop :=
  ∀ k D m, D = 3244 * common k + m → common k < 1118*m → budget k ≤ D

def projective_at : Prop :=
  ∀ (K : Type u) [Field K] [StarRing K] [NeZero (2 : K)] (k : ℕ),
    Proj K graphᶜ (budget k) (common k)

def fitting_at : Prop :=
  ∀ (K : Type u) [Field K] [NeZero (2 : K)] (k : ℕ), Fit K graph (budget k) (common k)

end Binary

def rational_value : Prop :=
  value = ((3626793 / 1118 : ℚ) : ℝ) ∧ 3244 < value ∧ value < 3245

def inverse_loss : Prop :=
  ∀ k, (budget k : ℝ) / common k = value + 8 / (1118 * (common k : ℝ))

def limit : Prop := Tendsto (fun k => (budget k : ℝ) / common k) atTop (𝓝 value)

def gap : Prop :=
  ∀ {D r m : ℕ}, 0 < r → D = 3244*r + m → r < 1118*m →
    value + 1 / (1118 * (r : ℝ)) ≤ (D : ℝ) / r

def Sharp.at_rank : Prop :=
  ∀ {M : ℕ → ℕ → Prop}, Sharp M → ∀ k, M (budget k) (common k) ∧
    (budget k : ℝ) / common k - infimum M = 8 / (1118 * (common k : ℝ))

def sharp_of_bounds : Prop :=
  ∀ {M : ℕ → ℕ → Prop},
    (∀ D r, 0 < r → M D r → ∃ m, D = 3244 * r + m ∧ r < 1118 * m) →
    (∀ k, M (budget k) (common k)) → Sharp M

def fit_nonempty : Prop :=
  ∀ {V : Type} [Fintype V] (K : Type u) [Field K] (G : SimpleGraph V),
    (ratioSet (Fit K G)).Nonempty

def char_iff : Prop := ∀ (K : Type u) [Field K], (2 : K) = 0 ↔ ringChar K = 2

namespace Binary

def proj_sharp : Prop :=
  ∀ (K : Type u) [Field K] [StarRing K] [NeZero (2 : K)], Sharp (Proj K graphᶜ)

def fit_sharp : Prop :=
  ∀ (K : Type u) [Field K] [NeZero (2 : K)], Sharp (Fit K graph)

def all_sharp : Prop := Sharp (AnyFit.{u} graph)

def all_lower : Prop := ∀ (K : Type u) [Field K], value ≤ haemers K graph

def across_eq : Prop := across.{u} graph = value

def char_two_gap : Prop :=
  ∀ (K : Type u) [Field K], ringChar K = 2 →
    value < 3244 + 59 / 65961 ∧ 3244 + 59 / 65961 ≤ haemers K graph

end Binary

/-! ## The edge count and the executable adjacency test -/

namespace Script

def peers_spec : Prop :=
  ∀ {X I : Type} (v w : Event X I), v ∈ peers w ↔ label v = label w

def incompatible_spec : Prop :=
  ∀ {X I : Type} (S : Script X I) (v w : Event X I),
    v ∈ S.incompatible w ↔ S.Conflict v w

def candidates_spec : Prop :=
  ∀ {X I : Type} (S : Script X I) (v w : Event X I),
    S.board.graph.Adj v w ↔ v ≠ w ∧ (v ∈ S.candidates w ∨ w ∈ S.candidates v)

end Script

open Script Finset
open scoped Classical

namespace Counts

def marks : Prop :=
  ∀ {V : Type} [Fintype V] (p : V → Prop) (s : Finset V),
    (∀ v, p v ↔ v ∈ s) → (∑ v, mark (p v)) = s.card

def diff : Prop :=
  ∀ {V : Type} [Fintype V] (v : V), (∑ w : V, mark (v ≠ w)) = Fintype.card V - 1

def oriented : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (∑ v, ∑ w, mark (G.Adj v w)) = 2 * Nat.card G.edgeSet

def complement : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    2 * Nat.card Gᶜ.edgeSet + 2 * Nat.card G.edgeSet = Fintype.card V * (Fintype.card V - 1)

def transfer_pairs : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    2 * Nat.card (transfer G).edgeSet =
      3 * (Fintype.card V * (Fintype.card V - 1)) + 2 * Fintype.card V + 2 * Nat.card G.edgeSet

def graph_size : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), Fintype.card V = 3244 →
    Nat.card G.edgeSet = 9584 → Nat.card (transfer G)ᶜ.edgeSet = 5257050

def same_block : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] (w : Event X I),
    (∑ v, mark (within v w)) = (peers w).toFinset.card - 1

def internal : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I],
    (∑ w : Event X I, ∑ v, mark (within v w)) =
      Fintype.card X * 2 + Fintype.card I * 12 + 2

def contributions : Prop :=
  ∀ {X I : Type} (S : Script X I) (v w : Event X I),
    mark (S.board.graph.Adj v w) =
      mark (within v w) + mark (S.Conflict v w) + mark (S.Conflict w v)

def incidences : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] (S : Script X I),
    (∑ w, ∑ v, mark (S.Conflict v w)) = (∑ i, rows S i) + 4

def tally : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I] (S : Script X I),
    2 * Nat.card S.board.graph.edgeSet =
      Fintype.card X * 2 + Fintype.card I * 12 + 2 + 2 * ((∑ i, rows S i) + 4)

def three : Prop :=
  ∀ {X I : Type} [DecidableEq X] [DecidableEq I] (S : Script X I) (i : I),
    (S.gate i).x ≠ (S.gate i).y → (S.gate i).x ≠ (S.gate i).z →
    (S.gate i).y ≠ (S.gate i).z → rows S i = 12

def pass : Prop :=
  ∀ {X I : Type} [DecidableEq X] [DecidableEq I] (S : Script X I) (i : I),
    (S.gate i).rule = .pass → (S.gate i).x ≠ (S.gate i).y →
    (S.gate i).z = (S.gate i).x → rows S i = 8

def opposite : Prop :=
  ∀ {X I : Type} [DecidableEq X] [DecidableEq I] (S : Script X I) (i : I),
    (S.gate i).rule = .opp → (S.gate i).x ≠ (S.gate i).z →
    (S.gate i).y = (S.gate i).x → rows S i = 10

end Counts

namespace Binary
open Counts

def initial_incidences : Prop := ∀ i : Law, rows script (.inl (.inl i)) = lawIncidences i

def split_incidences : Prop := ∀ x : Name × Bool, rows script (.inl (.inr x)) = 12

def six_incidences : Prop := ∀ x : (Name ⊕ Rel) × Fin 6, rows script (.inr x) = 12

def gate_incidences : Prop := (∑ i, rows script i) = 5942

def conflict_edges : Prop := Nat.card board.graph.edgeSet = 9584

def graph_edges : Prop := Nat.card graph.edgeSet = 5257050

open PackingToRank BoundaryDomains

def bd_table : Prop :=
  ∀ k, ∃ P : Table Vtx (order k), Fits .complex board.graph.Adj 0 P ∧
    totalRank P + 8 = 1118 * order k

def bd_near : Prop := ∀ k, common k ≤ packingRank board.graph (order k)

def bd_strict : Prop := ∀ m, 0 < m → packingRank board.graph m < 1118*m

def bd_endpoint : Prop := packingNumber board.graph = 1118

def bd_nonattainment : Prop := ¬ PackingAttained board.graph

def bd_budget : Prop := ∀ k, packingBudget board.graph (common k) = order k

def bd_dimension : Prop := ∀ k, rankDimension graphᶜ (common k) = budget k

def bd_xi : Prop := xiF graphᶜ = value

def bd_unattained : Prop := ¬ Attained graphᶜ

def bd_gap : Prop :=
  ∀ k, ((rankDimension graphᶜ (common k) : ℝ) / common k - xiF graphᶜ) *
    (1118 * common k) = 8

def complex_sharp : Prop := Sharp (Proj ℂ graphᶜ)

def simultaneous : Prop := Simultaneous.{u} graph

end Binary

def section16 : Prop :=
  (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), Simultaneous.{u} G) ∧
  value = ((3626793 / 1118 : ℚ) : ℝ) ∧ 3244 < value ∧ value < 3245 ∧
  StrictMono common ∧ (∀ k, 0 < common k) ∧ Tendsto common atTop atTop ∧
  (∀ k, (budget k : ℝ) / common k = value + 8 / (1118 * (common k : ℝ))) ∧
  Tendsto (fun k => (budget k : ℝ) / common k) atTop (𝓝 value)

def same_ranks : Prop :=
  ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
    Fintype.card W = 6489 ∧ Nat.card G.edgeSet = 5257050 ∧
    ∀ M : ℕ → ℕ → Prop, (M = Proj ℝ Gᶜ ∨ M = Proj ℂ Gᶜ ∨ M = AnyFit.{u} G ∨
      ∃ (K : Type u) (_ : Field K), ringChar K ≠ 2 ∧ M = Fit K G) →
      infimum M = 3244 + 1 / 1118 ∧ infimum M ∉ ratioSet M ∧
      (∀ D r, 0 < r → M D r → infimum M + 1 / (1118 * (r : ℝ)) ≤ (D : ℝ) / r) ∧
      ∀ k, IsLeast {D | M D (common k)} (budget k) ∧
        (budget k : ℝ) / common k - infimum M = 8 / (1118 * (common k : ℝ))

end TreeRank
end

namespace PackingToRank
open BoundaryDomains BoundaryDomains.Effective

def reads_inv : Prop :=
  ∀ {X : Oracle} {x : ℝ}, 0 < x → Reads X x → Reads X x⁻¹

def reads_add_nat : Prop :=
  ∀ (X : Oracle) (n : ℕ) (x : ℝ), Reads X ((n : ℝ) + x) ↔ Reads X x

def transfer_degree : Prop :=
  ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (X : Oracle),
    Reads X (xiF (transfer G)) ↔ Reads X (packingNumber G)

def halting_rank : Prop :=
  Factor.SiegelFourSquares → MIPHalting →
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (M : ℕ) (γ : ℝ),
      packingNumber G = M + 4 - γ ∧
      xiF (transfer G) = Fintype.card V + ((M : ℝ) + 4 - γ)⁻¹ ∧
      γ = M + 4 - (xiF (transfer G) - Fintype.card V)⁻¹ ∧
      1 ≤ (M : ℝ) + 4 - γ ∧
      (Fintype.card V : ℝ)⁻¹ ≤ xiF (transfer G) - Fintype.card V ∧
      (∀ X, Reads X γ ↔ Computes X Halt) ∧
      (∀ X, Reads X (xiF (transfer G)) ↔ Computes X Halt) ∧
      ¬ Reads Zero (xiF (transfer G))

end PackingToRank
