import Theoretical.Deck

/-! Integer columns for the reverse direction of the reader, in the order ++, −+, +−, −−. -/

noncomputable section
namespace Fifteen
open Module Submodule LinearMap
open scoped InnerProductSpace ComplexConjugate Classical
open PackingToRank (Space)

variable {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

def eps (a : Bool) : ℤ := if a then -1 else 1

def quad (w x y z : ℤ) : Answer → ℤ
  | (false,false) => w
  | (true,false) => x
  | (false,true) => y
  | (true,true) => z

/-- A real vector in each simultaneous eigenspace. Normalization is unnecessary. -/
def column (p : Prompt) (a : Answer) : Answer → ℤ :=
  let x := eps a.1
  let y := eps a.2
  match p with
  | none => fun c => if c = a then 1 else 0
  | some 0 => quad 1 y x (x*y)
  | some 1 => quad 1 y x (-(x*y))
  | some 2 => if a.1 then quad 0 1 0 y else quad 1 0 y 0
  | some 3 => if a.1 then quad 0 0 1 y else quad 1 y 0 0
  | some 4 => if a.1 then quad 0 1 y 0 else quad 1 0 0 y

def dot (v w : Answer → ℤ) :=
  v (false,false) * w (false,false) + v (true,false) * w (true,false) +
  v (false,true) * w (false,true) + v (true,true) * w (true,true)

theorem dot_sum (v w : Answer → ℤ) : dot v w = ∑ c, v c * w c := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dot]
  ring

theorem col_nonzero : ∀ p a, dot (column p a) (column p a) ≠ 0 := by decide

set_option maxRecDepth 4096 in
theorem col_pair : ∀ p a b, a ≠ b → dot (column p a) (column p b) = 0 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem col_cross : ∀ i j a b, bit (row i) j a ≠ bit (col j) i b →
    dot (column (row i) a) (column (col j) b) = 0 := by decide

def turn (U : Iso D) (c : Answer) : Iso D :=
  if c = (true,false) then U else ident D

namespace Frame
variable (L : Frame D E) (s : Site) (U : Iso D)

def liftColumn (v : Answer → ℤ) : D →ₗ[ℂ] E :=
  ∑ c, (v c : ℂ) • ((L.J (s.layout (.inl c))).toLinearMap.comp (turn U c).toLinearEquiv.toLinearMap)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem lift_apply (v : Answer → ℤ) (x : D) :
    L.liftColumn s U v x = ∑ c, (v c : ℂ) • L.J (s.layout (.inl c)) (turn U c x) := by
  simp [liftColumn, LinearMap.sum_apply]

theorem lift_coord (v : Answer → ℤ) (x : D) (a : Answer) :
    L.coord (s.layout (.inl a)) (L.liftColumn s U v x) = (v a : ℂ) • turn U a x := by
  rw [L.lift_apply, map_sum, Finset.sum_eq_single a]
  · rw [map_smul,L.coord_J]
  · intro c _ h
    rw [map_smul,L.coord_ne (by simp [Ne.symm h]),smul_zero]
  · simp

theorem column_inner (v w : Answer → ℤ) (x y : D) :
    ⟪L.liftColumn s U v x,L.liftColumn s U w y⟫_ℂ = (dot v w : ℂ) * ⟪x,y⟫_ℂ := by
  rw [L.lift_apply, sum_inner, dot_sum, Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [inner_smul_left,L.inner,L.lift_coord,inner_smul_right,
    (turn U c).inner_map_map,map_intCast,Int.cast_mul,mul_assoc]

def answer (p : Prompt) (a : Answer) := LinearMap.range (L.liftColumn s U (column p a))

theorem answer_dim (p a) : finrank ℂ (L.answer s U p a) = finrank ℂ D := by
  apply finrank_range_of_inj
  intro x y h
  have hz : L.liftColumn s U (column p a) (x-y) = 0 := by rw [map_sub,h,sub_self]
  have ht := L.column_inner s U (column p a) (column p a) (x-y) (x-y)
  rw [hz,inner_zero_left] at ht
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left
    (Int.cast_ne_zero.mpr (col_nonzero p a))))

theorem answer_ortho {p q a b} (h : dot (column p a) (column q b) = 0) :
    L.answer s U p a ⟂ L.answer s U q b := by
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [L.column_inner, h, Int.cast_zero, zero_mul]

theorem answer_public (p a k) :
    L.answer s U p a ⟂ L.block (s.layout (.inr k)) := by
  apply Submodule.isOrtho_iff_le.mpr
  rintro _ ⟨x,rfl⟩
  rw [L.orth_iff, L.lift_apply,map_sum]
  exact Finset.sum_eq_zero fun _ _ => by rw [map_smul,L.coord_ne (by simp),smul_zero]

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem first_row (a) : L.answer s U none a = L.block (s.layout (.inl a)) := by
  have he (x) : L.liftColumn s U (column none a) x = L.J (s.layout (.inl a)) (turn U a x) := by
    rw [L.lift_apply]
    simp [column]
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    rw [he]
    exact L.mem _ _
  · rintro ⟨x,rfl⟩
    exact ⟨(turn U a).symm x, by rw [he, (turn U a).apply_symm_apply]; rfl⟩

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem second_col (b) : L.answer s U (col 1) (false,b) = L.graph s U b := by
  unfold answer graph
  congr 1
  ext x
  rw [L.lift_apply, L.line_apply, Fintype.sum_prod_type]
  cases b <;> simp [column,col,quad,eps,turn,ident,add_comm]

end Frame

namespace Frame
variable {R : Type} (L : Frame D E) (S : R → Site) (U : R → Iso D)

def install : Deck R → Submodule ℂ E
  | .inl i => L.block i
  | .inr (r,k,a) => L.answer (S r) (U r) (some k) a

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem install_seat (r p a) :
    L.install S U (seat S r p (.inl a)) = L.answer (S r) (U r) p a := by
  cases p
  · exact (L.first_row _ _ _).symm
  · rfl

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem install_output (r b) :
    L.install S U (output r b) = L.graph (S r) (U r) b :=
  L.second_col _ _ _

theorem install_dim (w : Deck R) : finrank ℂ (L.install S U w) = finrank ℂ D := by
  rcases w with i | ⟨r,k,a⟩
  · exact L.dim i
  · exact L.answer_dim (S r) (U r) (some k) a

theorem compatible : Compatible S (L.install S U) := by
  intro x y edge
  cases edge with
  | axis i j h => exact L.orth h
  | panel r k u v h =>
    rcases u with a | a <;> rcases v with b | b
    · exact L.answer_ortho (S r) (U r) (col_pair (some k) a b (fun e => h (by rw [e])))
    · exact L.answer_public (S r) (U r) (some k) a b
    · exact (L.answer_public (S r) (U r) (some k) b a).symm
    · exact L.orth ((S r).layout.injective.ne h)
  | cross r i j a b h =>
    rw [L.install_seat,L.install_seat]
    exact L.answer_ortho (S r) (U r) (col_cross i j a b h)

end Frame

end Fifteen
end
