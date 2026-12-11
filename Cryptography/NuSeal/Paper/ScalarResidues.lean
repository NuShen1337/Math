module

public import Paper.ScalarCPA

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA FiniteLaw

/-- A fibre of reduction modulo Q contains either b or b+1 words, where b = floor(2^w/Q). -/
private theorem fibre_size (w Q : Nat) [NeZero Q] (z : Fin Q) :
    let b := 2^w / Q
    let F := {a : Word w // residueWord (NeZero.pos Q) a.toFin = z}
    b ≤ Fintype.card F ∧ Fintype.card F ≤ b+1 := by
  let b := 2^w / Q
  let F := {a : Word w // residueWord (NeZero.pos Q) a.toFin = z}
  let pack (k : Fin b) := Q*k.val+z.val
  have fits (k) : pack k < 2^w := calc
    _ < Q*(k.val+1) := by dsimp [pack]; rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ Q*b := Nat.mul_le_mul_left _ k.isLt
    _ ≤ 2^w := (Nat.mul_comm Q b) ▸ Nat.div_mul_le_self _ _
  let word (k : Fin b) := BitVec.ofNat w (pack k)
  have val (k) : (word k).toNat = pack k := Nat.mod_eq_of_lt (fits k)
  have image (k) : residueWord (NeZero.pos Q) (word k).toFin = z := by
    apply Fin.ext; change (word k).toNat % Q = _
    rw [val]; simp [pack, Nat.add_mod, Nat.mod_eq_of_lt z.isLt]
  let block (a : F) : Fin (b+1) := ⟨a.val.toNat/Q, Nat.lt_succ_of_le
    (Nat.div_le_div_right a.val.isLt.le)⟩
  constructor
  · have inj : Function.Injective (fun k => (⟨word k, image k⟩ : F)) := by
      intro k l h; apply Fin.ext
      have equal := congrArg (fun a : F => a.val.toNat) h
      change (word k).toNat = (word l).toNat at equal
      simp only [val, pack, Nat.add_right_cancel_iff] at equal
      exact Nat.eq_of_mul_eq_mul_left (NeZero.pos Q) equal
    simpa using Fintype.card_le_of_injective _ inj
  · have inj : Function.Injective block := by
      intro a c h; apply Subtype.ext; apply BitVec.eq_of_toNat_eq
      have hd := congrArg Fin.val h
      have ha := congrArg Fin.val a.property
      have hc := congrArg Fin.val c.property
      change a.val.toNat % Q = z.val at ha
      change c.val.toNat % Q = z.val at hc
      change a.val.toNat/Q = c.val.toNat/Q at hd
      calc
        _ = a.val.toNat%Q + Q*(a.val.toNat/Q) := (Nat.mod_add_div ..).symm
        _ = c.val.toNat%Q + Q*(c.val.toNat/Q) := by rw [ha, hc, hd]
        _ = _ := Nat.mod_add_div .. 
    simpa using Fintype.card_le_of_injective _ inj

/-- The factor 1/4 retains the cancellation between the two possible fibre sizes. -/
private theorem residue_tv (w Q : Nat) [NeZero Q] :
    ((uniform : FiniteLaw (Word w)).push (fun a => residueWord (NeZero.pos Q) a.toFin)).tv
      (uniform : FiniteLaw (Fin Q)) ≤ (Q:ℝ)/(4*(2:ℝ)^w) := by
  let M : ℝ := 2^w
  let b : ℝ := (2^w / Q : Nat)
  let a : ℝ := ((2^w % Q : Nat) : ℝ) / Q
  let p := (uniform : FiniteLaw (Word w)).push (fun v => residueWord (NeZero.pos Q) v.toFin)
  let u : FiniteLaw (Fin Q) := uniform
  let d (z : Fin Q) := M*(p.mass z - u.mass z)
  have hM : 0 < M := by dsimp [M]; positivity
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have a1 : a ≤ 1 := (div_le_one hQ).mpr (by exact_mod_cast (Nat.mod_lt _ (NeZero.pos Q)).le)
  have parts : M/(Q:ℝ) = b+a := by
    dsimp [M,b,a]; field_simp
    exact_mod_cast (Nat.mod_add_div (2^w) Q).symm.trans (by ring)
  have interval (z) : -a ≤ d z ∧ d z ≤ 1-a := by
    have mass : p.mass z = (Fintype.card {v : Word w // residueWord (NeZero.pos Q) v.toFin = z} : ℝ) / M := by
      simp [p, push, uniform, Fintype.card_subtype, ← Finset.sum_filter, M, nsmul_eq_mul, div_eq_mul_inv]
    have br := fibre_size w Q z
    have low : b ≤ (Fintype.card {v : Word w // residueWord (NeZero.pos Q) v.toFin = z} : ℝ) := by dsimp only [b]; exact_mod_cast br.1
    have high : (Fintype.card {v : Word w // residueWord (NeZero.pos Q) v.toFin = z} : ℝ) ≤ b+1 := by dsimp only [b]; exact_mod_cast br.2
    have eqn : d z = (Fintype.card {v : Word w // residueWord (NeZero.pos Q) v.toFin = z} : ℝ) - (b+a) := by
      dsimp only [d,u,uniform]; rw [mass, Fintype.card_fin, ← parts]
      field_simp
    change -a ≤ d z ∧ d z ≤ 1-a
    rw [eqn]; constructor <;> linarith
  have point (z) : |d z| ≤ (1-2*a)*d z + 1/2 := by
    have ⟨lo,hi⟩ := interval z
    rcases le_total 0 (d z) with h | h
    · rw [abs_of_nonneg h]; nlinarith [mul_nonneg a0 (sub_nonneg.mpr hi), sq_nonneg (a-1/2)]
    · rw [abs_of_nonpos h]; nlinarith [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr lo), sq_nonneg (a-1/2)]
  have total : ∑ z, d z = 0 := by simp [d, ← Finset.mul_sum, Finset.sum_sub_distrib, p.total, u.total]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun z _ => point z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, total, mul_zero, zero_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  change p.tv u ≤ Q/(4*M)
  simp only [d, abs_mul, abs_of_pos hM, ← Finset.mul_sum] at sum
  unfold tv
  apply (le_div_iff₀ (mul_pos (by norm_num) hM)).2; linarith

theorem residue_vector_tv (d w Q : Nat) [NeZero Q] :
    ((uniform : FiniteLaw (Fin d → Word w)).push
      (fun a i => residueWord (NeZero.pos Q) (a i).toFin)).tv (uniform : FiniteLaw (Fin d → Fin Q))
      ≤ (d : ℝ)*Q / (4*(2:ℝ)^w) := by
  rw [← iid_uniform (I := Fin d) (J := Word w), iid_push (I := Fin d) uniform (fun v : Word w => residueWord (NeZero.pos Q) v.toFin), ← iid_uniform (I := Fin d) (J := Fin Q)]
  calc
    _ ≤ _ := iid_tv _ _
    _ ≤ _ := by simpa only [Fintype.card_fin, mul_div_assoc] using
                  mul_le_mul_of_nonneg_left (residue_tv w Q) (Nat.cast_nonneg (α := ℝ) d)

set_option exponentiation.threshold 2048 in
theorem mask_bias : maskLaw.tv uniform < 1/(2:ℝ)^1044 := by
  apply lt_of_le_of_lt (residue_vector_tv n 1093 q)
  norm_num [n, q]

set_option exponentiation.threshold 2048 in
theorem grid_bias :
    ((uniform : FiniteLaw GridTape).push (fun a i => residueWord (NeZero.pos q) (a i).toFin)).tv
      (uniform : FiniteLaw (Row → Fin q)) < 1/(2:ℝ)^1044 := by
  apply lt_of_le_of_lt (residue_vector_tv (m+bits) 1094 q)
  norm_num [m, bits, q]

set_option exponentiation.threshold 2048 in
/-- The A marginal of keygen, before forming the correlated syndrome U. -/
theorem matrix_bias :
    ((uniform : FiniteLaw (Fin n → Fin m → Word 1109)).push
      (fun a i j => residueWord (NeZero.pos q) (a i j).toFin)).tv
        (uniform : FiniteLaw (Fin n → Fin m → Fin q)) < 1/(2:ℝ)^1044 := by
  let row (u : Fin m → Word 1109) := fun j => residueWord (NeZero.pos q) (u j).toFin
  change ((uniform : FiniteLaw (Fin n → Fin m → Word 1109)).push (fun a i => row (a i))).tv uniform < _
  rw [← iid_uniform (I := Fin n) (J := Fin m → Word 1109), iid_push uniform row,
      ← iid_uniform (I := Fin n) (J := Fin m → Fin q)]
  apply lt_of_le_of_lt (iid_tv _ _)
  simp only [Fintype.card_fin]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (residue_vector_tv m 1109 q) (Nat.cast_nonneg n))
  norm_num [n, m, q]

end NuSeal.OriginalScalar
