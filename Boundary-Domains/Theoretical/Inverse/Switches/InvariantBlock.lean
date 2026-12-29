import Theoretical.Inverse.Switches.SwitchInputs
import Theoretical.Foundations.Coefficients.Alignment
import Theoretical.Foundations.Costs.SupportBasis

/-! # A unitary on the one-eigenspace with the exact commutator rank budget -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open Module

theorem rank_ker_block {m : ℕ} (T : Block ℂ d m) :
    T.rank + finrank ℂ T.mulVecLin.ker = m := by
  simpa [Matrix.rank] using T.mulVecLin.finrank_range_add_finrank_ker

theorem kernel_frame (Y : Square d) :
    ∃ (e : ℕ) (Z : Block ℂ d e), Zᴴ*Z = 1 ∧ Y*Z = Z ∧
      e = finrank ℂ (1-Y).mulVecLin.ker ∧
      ∀ v, Y *ᵥ v = v → Z *ᵥ (Zᴴ *ᵥ v) = v := by
  obtain ⟨P,hp,he⟩ := projection_onto (1-Y).mulVecLin.ker
  obtain ⟨Z,hz,hz'⟩ := hp.basis
  have h₁ : Y*P = P := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec]
    have hh : P *ᵥ Pi.single i 1 ∈ (1-Y).mulVecLin.ker := he ▸
      (show P *ᵥ Pi.single i 1 ∈ P.mulVecLin.range from ⟨_,rfl⟩)
    rw [LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,one_mulVec,sub_eq_zero] at hh
    exact hh.symm
  have h₂ : P*Z = Z := (congrArg (fun B : Square d => B*Z) hz'.symm).trans
    (by rw [Matrix.mul_assoc,hz,Matrix.mul_one])
  refine ⟨P.rank,Z,hz,by
    calc
      Y * Z = Y * (P * Z) := by rw [h₂]
      _ = Z := by rw [← Matrix.mul_assoc,h₁,h₂],by rw [← he];rfl,?_⟩
  intro v hv
  have hh : v ∈ P.mulVecLin.range := by
    rw [he,LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,one_mulVec,hv,sub_self]
  obtain ⟨w,hw⟩ := hh
  rw [mulVecLin_apply] at hw
  rw [mulVec_mulVec,hz',← hw,mulVec_mulVec,hp.idem]

theorem restrict_unitary {m : ℕ} {Z : Block ℂ d m} (hz : Zᴴ*Z = 1)
    {Y : Square d} (hy : Y*Z = Z) (hs : ∀ v, Y *ᵥ v = v → Z *ᵥ (Zᴴ *ᵥ v) = v)
    (X : Square d) (hx : X ∈ unitary (Square d)) :
    ∃ U : Square m, U ∈ unitary (Square m) ∧
      (X*Z-Z*U).rank ≤ (Y*X-X*Y).rank := by
  let C := (Y*X-X*Y)*Z
  obtain ⟨P,hp,he⟩ := projection_onto C.mulVecLin.ker
  have hi (v : Fin m → ℂ) (hv : v ∈ C.mulVecLin.ker) :
      Z *ᵥ (Zᴴ *ᵥ ((X*Z) *ᵥ v)) = (X*Z) *ᵥ v := by
    apply hs
    rw [LinearMap.mem_ker,mulVecLin_apply,show C = (Y*X-X*Y)*Z from rfl,Matrix.sub_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,hy,sub_mulVec,sub_eq_zero,← mulVec_mulVec] at hv
    exact hv
  let D := X*Z*P
  have hD : Z*(Zᴴ*D) = D := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec,← mulVec_mulVec]
    have hm : P *ᵥ Pi.single i 1 ∈ C.mulVecLin.ker := by rw [← he]; exact ⟨_,rfl⟩
    have ht := hi _ hm
    rw [mulVec_mulVec (M := X*Z)] at ht
    exact ht
  have hg : Pᴴ*P = (Zᴴ*D)ᴴ*(Zᴴ*D) := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,hD]
    have hu : Xᴴ * X = 1 := hx.1
    simp only [D,conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Xᴴ,hu,Matrix.one_mul,← Matrix.mul_assoc Zᴴ,hz,Matrix.one_mul]
  obtain ⟨U,-,hU⟩ := Alignment.align (F := .complex) (fun _ _ => trivial)
    (fun _ _ => trivial) hg
  refine ⟨U.val,U.property,?_⟩
  have hk : C.mulVecLin.ker ≤ (X*Z-Z*U.val).mulVecLin.ker := by
    rw [← he]
    rintro _ ⟨v,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,
      Matrix.sub_mul,Matrix.mul_assoc Z,hU,hD,show X*Z*P = D from rfl,sub_self,zero_mulVec]
  have h₁ := Submodule.finrank_mono hk
  have h₂ := rank_ker_block C
  have h₃ := rank_ker_block (X*Z-Z*U.val)
  exact le_trans (show (X*Z-Z*U.val).rank ≤ C.rank by omega) (rank_mul_le_left _ _)

end BoundaryDomains.Program
