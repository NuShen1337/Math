import Paper.Foundations.Reader.AxisShift
import Paper.Foundations.Reader.GridRelations

/-! # Two permutations and two diagonal signs realize all the cells -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}
variable {Z : Answer → Block ℂ d m}

theorem Bases.flip_relations (h : Bases R Z) (hr : Resolution K R) :
    Complete K (questions K (sign R .fst) (sign R .snd) (shift Z secondFlip) (shift Z firstFlip)) := by
  have hd := h.shift_symmetry hr secondFlip (by rintro ⟨x,y⟩;simp [secondFlip])
  have he := h.shift_symmetry hr firstFlip (by rintro ⟨x,y⟩;simp [firstFlip])
  refine from_symmetries (hr.symmetry _) (hr.symmetry _) hd he hr.sign_comm.symm ?_ ?_ ?_ ?_ ?_
  · refine h.ext hr (by rw [Matrix.mul_assoc,he.right])
      (by rw [Matrix.mul_assoc,hd.right]) fun i => ?_
    rw [Matrix.mul_assoc,Matrix.mul_assoc,h.act hr,h.act hr,h.act hr,h.act hr]
    rfl
  · refine h.ext hr (by rw [Matrix.mul_assoc,hd.right])
      (by rw [Matrix.mul_assoc,hr.sign_right]) fun i => ?_
    rcases i with ⟨_|_,_|_⟩ <;> simp [Matrix.mul_assoc,h.act hr,h.first hr,secondFlip]
  · refine h.ext hr (by rw [Matrix.mul_assoc,he.right])
      (by rw [Matrix.mul_assoc,hr.sign_right]) fun i => ?_
    rcases i with ⟨_|_,_|_⟩ <;> simp [Matrix.mul_assoc,h.act hr,h.second hr,firstFlip]
  · refine h.ext hr (by rw [Matrix.mul_assoc,he.right])
      (by rw [Matrix.neg_mul,Matrix.mul_assoc,hr.sign_right]) fun i => ?_
    rcases i with ⟨_|_,_|_⟩ <;> simp [Matrix.mul_assoc,h.act hr,h.first hr,firstFlip]
  · refine h.ext hr (by rw [Matrix.mul_assoc,hd.right])
      (by rw [Matrix.neg_mul,Matrix.mul_assoc,hr.sign_right]) fun i => ?_
    rcases i with ⟨_|_,_|_⟩ <;> simp [Matrix.mul_assoc,h.act hr,h.second hr,secondFlip]

theorem Bases.output (h : Bases R Z) (hr : Resolution K R)
    (hu : AxisMap (R (false,false)) (R (true,false)) U)
    (he : Z (true,false) = U * Z (false,false)) :
    shift Z firstFlip * R (false,false) = U := by
  rw [← h.span,← Matrix.mul_assoc,h.act hr]
  change Z (true,false) * (Z (false,false))ᴴ = _
  rw [he,Matrix.mul_assoc,h.span,hu.right]

theorem realize (hr : Resolution K R) (he : ∀ i, (R i).rank = m)
    (hu : AxisMap (R (false,false)) (R (true,false)) U) :
    ∃ g : Grid d, Complete K g ∧ g.r₁ = R ∧ ∀ s,
      g.c₂ (false,s) = graph (R (false,false)) (R (true,false)) U s := by
  obtain ⟨Z,hz,hv⟩ := chosen_bases hr he hu
  let g := questions K (sign R .fst) (sign R .snd) (shift Z secondFlip) (shift Z firstFlip)
  have hg : Complete K g := hz.flip_relations hr
  have h : g.r₁ = R := joint_of_answers hr
  refine ⟨g,hg,h,fun s => ?_⟩
  have h' : sign g.c₂ .snd = shift Z firstFlip :=
    joint_second _ (hz.shift_symmetry hr firstFlip (by rintro ⟨x,y⟩;simp [firstFlip]))
  rw [hg.outputs,h,h',hz.output hr hu hv]

end BoundaryDomains.Reader
