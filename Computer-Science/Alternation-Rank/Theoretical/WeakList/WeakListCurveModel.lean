import Theoretical.WeakList.WeakListAlgebraModel
import Theoretical.Witness.ProbabilityModel
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Log

namespace NPOracle.WeakList

section Curves

variable {α : Type} (R : RingOps α)

/-- Quadratic curve `C(t) = x + t · u + t² · v` in `α^s`. -/
def quadCurve {s : Nat} (x u v : Fin s → α) (t : α) : Fin s → α :=
  fun i => R.add (x i) (R.add (R.mul t (u i)) (R.mul (R.mul t t) (v i)))

/-- Quadratic curve pinned at `C(0) = x` and `C(t₀) = a` (for invertible `t₀`). -/
def pinnedCurve {s : Nat} (x a v : Fin s → α) (t₀ t : α) : Fin s → α :=
  let u : Fin s → α := fun i =>
    R.mul (R.sub (R.sub (a i) (x i)) (R.mul (R.mul t₀ t₀) (v i))) (R.inv t₀)
  quadCurve R x u v t

/-- Total version of `pinnedCurve` over all `t₀ ∈ α`: when `t₀ = 0`, returns the
input-independent fallback point `a`. -/
def pinnedCurveWithZero {s : Nat} (x a v : Fin s → α) (t₀ t : α) : Fin s → α :=
  if R.eq t₀ R.zero then a else pinnedCurve R x a v t₀ t

/-- Standard Sudan sample-count parameter `J = 10^6 · (B + 1) · (D + 1) · ρ⁻¹²`. -/
def sudanJ (B D ρInv : Nat) : Nat :=
  1000000 * (B + 1) * (D + 1) * ρInv ^ 2

/-- Standard Sudan weighted-degree parameter `W = ⌊J / (4 · ρ⁻¹)⌋`. -/
def sudanW (J ρInv : Nat) : Nat :=
  J / (4 * ρInv)

/-- Standard Sudan curve-degree parameter `D = max 1 (2 · d)`. -/
def sudanD (d : Nat) : Nat :=
  max 1 (2 * d)

/-- Number of Cantor–Zassenhaus trace-splitting rounds achieving failure `≤ 10⁻⁴ / scale`. -/
def czRounds (bound : Nat) : Nat :=
  Nat.clog 2 (10000 * bound + 1)

/-- Assemble the `J * B` optional `(t_j, b)` sample points from `J` abscissas and
up to `B` optional oracle answers per abscissa. -/
def curveSamples {J B : Nat} (pts : Fin J → α) (lists : Fin J → Fin B → Option α) :
    Fin (J * B) → Option (α × α) := fun idx =>
  if hB : 0 < B then
    let j : Fin J := ⟨idx.val / B, (Nat.div_lt_iff_lt_mul hB).mpr idx.isLt⟩
    let b : Fin B := ⟨idx.val % B, Nat.mod_lt _ hB⟩
    match lists j b with
    | none => none
    | some y => some (pts j, y)
  else none

/-- Extract the constant term of every candidate polynomial returned by `sudanDecode`. -/
def curveDecodeValues {J B D W t : Nat} (h : Nat)
    (pts : Fin J → α) (lists : Fin J → Fin B → Option α) (rs : Fin t → α) :
    Fin (W / D) → Option α := fun i =>
  match sudanDecode R D W (J * B) t h rs (curveSamples pts lists) i with
  | none => none
  | some p => some (p ⟨0, Nat.succ_pos D⟩)

/-- Local decoder `D_{a, z}(x)` given the pinned-curve list outputs, `t₀`, `z = Z(a)`,
and Cantor–Zassenhaus coins `rs`. Returns `none` when `t₀ = 0`. -/
def localDecoder {J B D W t : Nat} (h : Nat)
    (pts : Fin J → α) (lists : Fin J → Fin B → Option α) (rs : Fin t → α)
    (t₀ z : α) : Option α :=
  if R.eq t₀ R.zero then none
  else
    let cands := sudanDecode R D W (J * B) t h rs (curveSamples pts lists)
    filterUniqueRoot R cands t₀ z

/-- Restriction of a multivariate polynomial `Z` to a quadratic curve over a field `F`. -/
noncomputable def restrictQuadCurve {F : Type} [CommSemiring F] {s : Nat}
    (Z : MvPolynomial (Fin s) F) (x u v : Fin s → F) : Polynomial F :=
  MvPolynomial.aeval (fun i : Fin s =>
    Polynomial.C (x i) + Polynomial.X * Polynomial.C (u i) +
      Polynomial.X ^ 2 * Polynomial.C (v i)) Z

/-- Generic weak-list hit event on `(u, r)` for a point oracle `A` outputting `≤ B` candidates. -/
def ListHits {β : Type} {B : Nat} (out : Fin B → Option β) (target : β) : Prop :=
  ∃ b : Fin B, out b = some target

end Curves

end NPOracle.WeakList
