import Theoretical.Foundations.GroupActions.Average

/-! # The real trace pairing on Hermitian matrices -/

noncomputable section
namespace BoundaryDomains.Forms

open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open RankCost

variable {d : ℕ}

theorem tprod_comm (X Y : Sq d) : tprod X Y = tprod Y X := by
  rw [tprod,trace_mul_comm,tprod]

theorem tprod_add (X Y Z : Sq d) : tprod X (Y+Z) = tprod X Y + tprod X Z := by
  rw [tprod,mul_add,trace_add,Complex.add_re]; rfl

theorem tprod_sub (X Y Z : Sq d) : tprod X (Y-Z) = tprod X Y - tprod X Z := by
  rw [tprod,mul_sub,trace_sub,Complex.sub_re]; rfl

theorem tprod_sub_left (X Y Z : Sq d) : tprod (X-Y) Z = tprod X Z - tprod Y Z := by
  rw [tprod,sub_mul,trace_sub,Complex.sub_re]; rfl

theorem tprod_scale (X Y : Sq d) (r : ℝ) : tprod X (r • Y) = r * tprod X Y := by
  rw [tprod,mul_smul_comm,trace_smul,Complex.smul_re,smul_eq_mul]; rfl

theorem tprod_self (X : Sq d) : tprod X X = trSquare X := by
  rfl

theorem trSquare_sub (X Y : Sq d) :
    trSquare (X-Y) = trSquare X + trSquare Y - 2*tprod X Y := by
  rw [← tprod_self,tprod_sub,tprod_sub_left,tprod_sub_left,tprod_comm Y X,
    tprod_self,tprod_self]
  ring

theorem trSquare_add (X Y : Sq d) :
    trSquare (X+Y) = trSquare X + trSquare Y + 2*tprod X Y := by
  simp only [trSquare,tprod,mul_add,add_mul,trace_add,Complex.add_re,trace_mul_comm Y X]
  ring

theorem trSquare_scale (r : ℝ) (X : Sq d) : trSquare (r • X) = r^2*trSquare X := by
  rw [← tprod_self,tprod_scale,tprod_comm,tprod_scale,tprod_self]
  ring

theorem trSquare_nonneg {X : Sq d} (h : X.IsHermitian) : 0 ≤ trSquare X := by
  rw [square_norm h]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem trSquare_vanish {X : Sq d} (h : X.IsHermitian) (hz : trSquare X = 0) : X = 0 := by
  rw [square_norm h] at hz
  have hr := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg fun j _ => Complex.normSq_nonneg (X i j))).mp hz
  ext i j
  have ht := (sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (X i k))).mp
    (hr i (mem_univ _)) j (mem_univ _)
  exact Complex.normSq_eq_zero.mp ht

theorem trace_cauchy {X Y : Sq d} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    tprod X Y ^ 2 ≤ trSquare X * trSquare Y := by
  rcases (trSquare_nonneg hy).eq_or_lt with he|hp
  · rw [trSquare_vanish hy he.symm]
    simp [tprod,trSquare]
  let r := tprod X Y / trSquare Y
  have h := trSquare_nonneg (hx.sub (hy.smul (show IsSelfAdjoint r from star_trivial r)))
  rw [trSquare_sub,trSquare_scale,tprod_scale] at h
  unfold r at h
  field_simp at h
  linarith

theorem trace_le_root {X Y : Sq d} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    tprod X Y ≤ Real.sqrt (trSquare X) * Real.sqrt (trSquare Y) := by
  rw [← Real.sqrt_mul (trSquare_nonneg hx)]
  refine (le_abs_self _).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (trace_cauchy hx hy)

theorem trSquare_rank [NeZero d] {X : Sq d} (hx : X.IsHermitian) (hb : ‖X‖ ≤ 2) :
    trSquare X ≤ 4 * X.rank := by
  classical
  let U := hx.eigenvectorUnitary
  let a := hx.eigenvalues
  have ha : X = resolve U a := hx.spectral_theorem
  rw [ha,trSquare,resolve_mul,resolve_trace,resolve_rank,← Finset.sum_boole,Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases he : a k = 0
  · simp [he]
  rw [ite_eq_left he]
  have hh : ‖a k‖ ≤ 2 := (spectrum.norm_le_norm_of_mem
    (hx.eigenvalues_mem_spectrum_real k)).trans hb
  rw [Real.norm_eq_abs,abs_le] at hh
  nlinarith

variable {G : Type} [Group G] [Fintype G]

theorem tprod_average {ρ : G →* Sq d} (h : Isometric ρ) {Y : Sq d}
    (hY : Invariant ρ Y) (X : Sq d) : tprod Y (average ρ X) = tprod Y X := by
  exact average_pair h hY X

theorem average_deficit {ρ : G →* Sq d} (h : Isometric ρ) (X : Sq d) :
    trSquare (X-average ρ X) = trSquare X - trSquare (average ρ X) := by
  rw [trSquare_sub,tprod_comm]
  have he : tprod (average ρ X) X = trSquare (average ρ X) := average_square h X
  rw [he]
  ring

theorem average_le {ρ : G →* Sq d} (h : Isometric ρ) {X : Sq d} (hx : X.IsHermitian) :
    trSquare (average ρ X) ≤ trSquare X := by
  have h0 := trSquare_nonneg (hx.sub (average_hermitian ρ hx))
  rw [average_deficit h] at h0
  exact sub_nonneg.mp h0

theorem average_complement {ρ : G →* Sq d} (h : Isometric ρ) {X : Sq d} (hx : X.IsHermitian) :
    trSquare (X-average ρ X) ≤ trSquare X := by
  rw [average_deficit h]
  exact sub_le_self _ (trSquare_nonneg (average_hermitian ρ hx))

end BoundaryDomains.Forms
