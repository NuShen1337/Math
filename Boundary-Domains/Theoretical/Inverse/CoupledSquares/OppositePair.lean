import Theoretical.Inverse.CoupledSquares.AntiPair

/-! # Extracting both anticommutators from the six triple constraints -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

theorem opposite_estimates {U W R S L : Square d}
    (ha : Symmetry 1 A) (hb : Symmetry 1 B) (hc : Symmetry 1 C) (hd : Symmetry 1 D)
    (hu : Symmetry 1 U) (hw : Symmetry 1 W) (hr : Symmetry 1 R)
    (hab : ‖A*B-U‖ ≤ 3*δ) (hcd : ‖C*D-W‖ ≤ 3*δ)
    (hac : ‖A*C-R‖ ≤ 3*δ) (hbd : ‖B*D-S‖ ≤ 3*δ)
    (hrs : ‖R*S-L‖ ≤ 3*δ) (huw : ‖U*W-(-L)‖ ≤ 3*δ)
    (hca : ‖A*C-C*A‖ ≤ 4*δ) (hdb : ‖B*D-D*B‖ ≤ 4*δ)
    (hwu : ‖U*W-W*U‖ ≤ 4*δ) : ‖B*C+C*B‖ ≤ 18*δ ∧ ‖D*A+A*D‖ ≤ 30*δ := by
  have h₁ := substitute hc hd hu hab hcd huw
  have h₂ := substitute hb hd hr hac hbd hrs
  rw [norm_sub_rev] at hwu
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hwu huw)
  have h₄ := substitute ha hb hw hcd hab h₃
  have h₅ := flip_factors ha hb hc hd hca hdb h₂
  exact ⟨(cancel_pair ha hd h₁ h₂).trans_eq (by ring),(cancel_pair hc hb h₄ h₅).trans_eq (by ring)⟩

variable {T : Family r d}

theorem square_anti (h : ∀ q, Resolution 1 (T q)) (hs : Consistent T δ) (i : Fin r) :
    let A := read T (corner i (false,false))
    let B := read T (corner i (true,false))
    let C := read T (corner i (true,true))
    let D := read T (corner i (false,true))
    ‖B*C+C*B‖ ≤ 18*δ ∧ ‖D*A+A*D‖ ≤ 30*δ := by
  exact opposite_estimates (U := read T (aux i 0)) (W := read T (aux i 1))
    (R := read T (aux i 2)) (S := read T (aux i 3)) (L := read T (aux i 4))
    (read_sign h _) (read_sign h _) (read_sign h _) (read_sign h _)
    (read_sign h _) (read_sign h _) (read_sign h _)
    (read_pair (q := base i .r₁) h hs rfl) (read_pair (q := base i .r₂) h hs rfl)
    (read_pair (q := base i .c₁) h hs rfl) (read_pair (q := base i .c₂) h hs rfl)
    (read_pair (q := base i .r₃) h hs rfl) (read_odd (q := base i .c₃) h hs rfl)
    (read_commute h hs (base i .c₁)) (read_commute h hs (base i .c₂))
    (read_commute h hs (base i .c₃))

end BoundaryDomains.Coupled
