import Theoretical.Foundations.Coefficients.Gram

/-! # Entrywise field closure for the four experiments -/

noncomputable section
namespace BoundaryDomains.Coeff
open Matrix

variable {F : Coeff} {x y : ℂ}

theorem rational_scalar (F : Coeff) (q : ℚ) : F.admits q := by
  cases F with
  | rational => exact ⟨q,rfl⟩
  | gaussian => exact ⟨q,0,by simp⟩
  | real => exact Complex.ratCast_im q
  | complex => trivial

theorem add (hx : F.admits x) (hy : F.admits y) : F.admits (x+y) := by
  cases F with
  | rational =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,by simp⟩
  | gaussian =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by push_cast; ring⟩
  | real =>
    change x.im = 0 at hx
    change y.im = 0 at hy
    exact (Complex.add_im x y).trans (by rw [hx,hy,add_zero])
  | complex => trivial

theorem neg (hx : F.admits x) : F.admits (-x) := by
  cases F with
  | rational =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨-a,by simp⟩
  | gaussian =>
    obtain ⟨a,b,rfl⟩ := hx
    exact ⟨-a,-b,by push_cast; ring⟩
  | real =>
    change x.im = 0 at hx
    exact (Complex.neg_im x).trans (by rw [hx,neg_zero])
  | complex => trivial

theorem sub (hx : F.admits x) (hy : F.admits y) : F.admits (x-y) := by
  rw [sub_eq_add_neg]
  exact add hx (neg hy)

theorem mul (hx : F.admits x) (hy : F.admits y) : F.admits (x*y) := by
  cases F with
  | rational =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a*b,by simp⟩
  | gaussian =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    refine ⟨a*c-b*d,a*d+b*c,?_⟩
    apply Complex.ext <;> simp
  | real =>
    change x.im = 0 at hx
    change y.im = 0 at hy
    exact (Complex.mul_im x y).trans (by simp [hx,hy])
  | complex => trivial

theorem conj (hx : F.admits x) : F.admits (star x) := by
  cases F with
  | rational =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨a,by simp⟩
  | gaussian =>
    obtain ⟨a,b,rfl⟩ := hx
    exact ⟨a,-b,by simp⟩
  | real =>
    change x.im = 0 at hx
    change (star x).im = 0
    simp [hx]
  | complex => trivial

theorem inv (hx : F.admits x) : F.admits x⁻¹ := by
  cases F with
  | rational =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨a⁻¹,by simp⟩
  | gaussian =>
    have hc := conj hx
    rw [Complex.inv_def]
    apply mul hc
    obtain ⟨a,b,rfl⟩ := hx
    have hh := rational_scalar gaussian ((a*a+b*b)⁻¹)
    simpa [Complex.normSq_apply] using hh
  | real =>
    change x.im = 0 at hx
    change (x⁻¹).im = 0
    rw [Complex.inv_def]
    simp [hx]
  | complex => trivial

theorem subfield (F : Coeff) : ∃ K : Subfield ℂ, ∀ z, z ∈ K ↔ F.admits z := by
  let K : Subfield ℂ := {
    carrier := {z | F.admits z}
    one_mem' := F.one
    zero_mem' := F.zero
    add_mem' := fun hx hy => add hx hy
    mul_mem' := fun hx hy => mul hx hy
    neg_mem' := fun hx => neg hx
    inv_mem' := fun _ hx => inv hx }
  exact ⟨K,fun _ => Iff.rfl⟩

variable {α β γ : Type} [Fintype β] {A : Matrix α β ℂ} {B : Matrix β γ ℂ}

theorem product (ha : ∀ i j, F.admits (A i j)) (hb : ∀ i j, F.admits (B i j))
    (i : α) (j : γ) : F.admits ((A*B) i j) := by
  obtain ⟨K,hk⟩ := subfield F
  rw [Matrix.mul_apply,← hk]
  exact K.sum_mem fun k _ => (hk _).mpr (mul (ha i k) (hb k j))

theorem nonsingular [DecidableEq β] {A : Matrix β β ℂ} (ha : ∀ i j, F.admits (A i j))
    (i j : β) : F.admits ((A⁻¹) i j) := by
  obtain ⟨K,hk⟩ := subfield F
  let B : Matrix β β K := Matrix.of fun i j => ⟨A i j,(hk _).mpr (ha i j)⟩
  let f := K.subtype
  have h₁ : f B.det = (B.map f).det := f.map_det B
  have h₂ : B.adjugate.map f = (B.map f).adjugate := f.map_adjugate B
  have he : (B⁻¹).map f = (B.map f)⁻¹ := by
    ext a b
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.map_apply,Matrix.smul_apply,
      smul_eq_mul,_root_.map_mul,map_inv₀]
    rw [h₁,← h₂,Matrix.map_apply]
  have he' : B.map f = A := rfl
  rw [he'] at he
  rw [← he, ← hk]
  exact ((B⁻¹) i j).property

theorem projected [DecidableEq β] {d : ℕ} {X : Matrix (Fin d) β ℂ}
    (hx : ∀ i j, F.admits (X i j)) (i j : Fin d) :
    F.admits (columnProjection X i j) := by
  have hs : ∀ a b, F.admits (Xᴴ a b) := fun a b => conj (hx b a)
  exact product (product hx (nonsingular (product hs hx))) hs i j

end BoundaryDomains.Coeff
