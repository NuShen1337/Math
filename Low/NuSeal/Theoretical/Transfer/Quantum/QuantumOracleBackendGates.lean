import Theoretical.Circuits.EncodedOracleDAG
import MathlibImports

/-!
# A closed finite quantum gate alphabet and its exact amplitude semantics

The only quantum gates are X, H, T and CNOT. Operands are bounded wire indices;
no matrix, channel, amplitude oracle, or host transition is supplied by a caller.
An amplitude vector is a semantic object, not a classical encoding of quantum
workspace. At least one quantum wire is reserved, even for a classical program.
The norm and measurement identities below apply also to unnormalized branches.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG
open scoped BigOperators

abbrev Register (q : Nat) := Bits (q + 1)
abbrev Amplitude (q : Nat) := Register q → ℂ

noncomputable def mass {q : Nat} (ψ : Amplitude q) : ℝ :=
  ∑ b, Complex.normSq (ψ b)

theorem mass_nonneg {q : Nat} (ψ : Amplitude q) : 0 ≤ mass ψ :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

@[simp] theorem mass_zero {q : Nat} : mass (fun _ : Register q => (0 : ℂ)) = 0 := by
  simp [mass]

def zeroState (q : Nat) : Amplitude q :=
  fun b => if b = (fun _ => false) then 1 else 0

@[simp] theorem mass_zeroState (q : Nat) : mass (zeroState q) = 1 := by
  classical
  simp [mass, zeroState]

def flip {q : Nat} (i : Fin (q + 1)) (b : Register q) : Register q :=
  Function.update b i (!(b i))

@[simp] theorem flip_self {q : Nat} (i : Fin (q + 1)) (b : Register q) :
    flip i b i = !(b i) := by simp [flip]

@[simp] theorem flip_other {q : Nat} (i j : Fin (q + 1)) (b : Register q)
    (h : j ≠ i) : flip i b j = b j := by simp [flip, h]

@[simp] theorem flip_flip {q : Nat} (i : Fin (q + 1)) (b : Register q) :
    flip i (flip i b) = b := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

def flipEquiv {q : Nat} (i : Fin (q + 1)) : Register q ≃ Register q where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

def controlledFlip {q : Nat} (c t : Fin (q + 1)) (b : Register q) : Register q :=
  if b c then flip t b else b

theorem controlledFlip_involutive {q : Nat} (c t : Fin (q + 1)) (h : c ≠ t)
    (b : Register q) : controlledFlip c t (controlledFlip c t b) = b := by
  cases hc : b c <;> simp [controlledFlip, hc, flip_other, h]

def controlledFlipEquiv {q : Nat} (c t : Fin (q + 1)) (h : c ≠ t) :
    Register q ≃ Register q where
  toFun := controlledFlip c t
  invFun := controlledFlip c t
  left_inv := controlledFlip_involutive c t h
  right_inv := controlledFlip_involutive c t h

theorem mass_permute {q : Nat} (e : Register q ≃ Register q) (ψ : Amplitude q) :
    mass (fun b => ψ (e b)) = mass ψ := by
  exact Equiv.sum_comp e (fun b => Complex.normSq (ψ b))

noncomputable def sqrtTwo : ℂ := (Real.sqrt 2 : ℝ)

@[simp] theorem normSq_sqrtTwo : Complex.normSq sqrtTwo = 2 := by
  simp only [sqrtTwo, Complex.normSq_ofReal]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

noncomputable def phaseT : ℂ := (1 + Complex.I) / sqrtTwo

@[simp] theorem normSq_phaseT : Complex.normSq phaseT = 1 := by
  norm_num [phaseT, Complex.normSq_div, Complex.normSq_add, Complex.mul_re,
    Complex.normSq_I]

noncomputable def hadamard {q : Nat} (i : Fin (q + 1)) (ψ : Amplitude q) :
    Amplitude q := fun b =>
  let a₀ := ψ (Fin.insertNth i false (i.removeNth b))
  let a₁ := ψ (Fin.insertNth i true (i.removeNth b))
  (if b i then a₀ - a₁ else a₀ + a₁) / sqrtTwo

theorem hadamard_pair_mass (a b : ℂ) :
    Complex.normSq ((a + b) / sqrtTwo) +
      Complex.normSq ((a - b) / sqrtTwo) = Complex.normSq a + Complex.normSq b := by
  simp only [Complex.normSq_div, normSq_sqrtTwo,
    Complex.normSq_add, Complex.normSq_sub]
  ring

theorem sum_register_split {q : Nat} (i : Fin (q + 1)) (f : Register q → ℝ) :
    ∑ b, f b = ∑ r : Bits q,
      (f (Fin.insertNth i true r) + f (Fin.insertNth i false r)) := by
  calc
    _ = ∑ z : Bool × Bits q, f (Fin.insertNth i z.1 z.2) :=
      (Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (q + 1) => Bool) i) f).symm
    _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]

theorem mass_hadamard {q : Nat} (i : Fin (q + 1)) (ψ : Amplitude q) :
    mass (hadamard i ψ) = mass ψ := by
  unfold mass
  rw [sum_register_split i (fun b => Complex.normSq (hadamard i ψ b)),
    sum_register_split i (fun b => Complex.normSq (ψ b))]
  apply Finset.sum_congr rfl
  intro b _
  simp only [hadamard,
    Fin.insertNth_apply_same, Fin.removeNth_insertNth, Bool.false_eq_true,
    ↓reduceIte]
  have h := hadamard_pair_mass
    (ψ (Fin.insertNth i false b)) (ψ (Fin.insertNth i true b))
  linarith

noncomputable def phase {q : Nat} (i : Fin (q + 1)) (ψ : Amplitude q) :
    Amplitude q := fun b => if b i then phaseT * ψ b else ψ b

theorem mass_phase {q : Nat} (i : Fin (q + 1)) (ψ : Amplitude q) :
    mass (phase i ψ) = mass ψ := by
  apply Finset.sum_congr rfl
  intro b _
  cases hb : b i <;> simp [phase, hb, Complex.normSq_mul]

/-- Wire operands are data; gate matrices are fixed by the four constructors. -/
inductive Gate (q : Nat)
  | x (target : Fin (q + 1))
  | h (target : Fin (q + 1))
  | t (target : Fin (q + 1))
  | cnot (control target : Fin (q + 1)) (distinct : control ≠ target)

noncomputable def Gate.apply {q : Nat} : Gate q → Amplitude q → Amplitude q
  | .x i, ψ => fun b => ψ (flip i b)
  | .h i, ψ => hadamard i ψ
  | .t i, ψ => phase i ψ
  | .cnot control target _, ψ => fun b => ψ (controlledFlip control target b)

theorem Gate.mass_apply {q : Nat} (g : Gate q) (ψ : Amplitude q) :
    mass (g.apply ψ) = mass ψ := by
  cases g with
  | x i => exact mass_permute (flipEquiv i) ψ
  | h i => exact mass_hadamard i ψ
  | t i => exact mass_phase i ψ
  | cnot c t h => exact mass_permute (controlledFlipEquiv c t h) ψ

/-- An unnormalized computational-basis measurement branch. -/
def project {q : Nat} (i : Fin (q + 1)) (result : Bool) (ψ : Amplitude q) :
    Amplitude q := fun b => if b i = result then ψ b else 0

theorem mass_project {q : Nat} (i : Fin (q + 1)) (ψ : Amplitude q) :
    mass (project i false ψ) + mass (project i true ψ) = mass ψ := by
  rw [mass, mass, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases hb : b i <;> simp [project, hb]

end NuSeal.QuantumOracleBackend
