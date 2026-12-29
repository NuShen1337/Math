import Statement.Inverse.Shortening.GateData
import Theoretical.Inverse.Programs.ProgramEval
import Theoretical.Inverse.Averages.TwoPhases

/-! # Evaluation under a relabeling of the wires -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem atom_neg (a : Atom V) (X : Table V d) : (Atom.neg a).read X = -a.read X := by
  simp [Atom.read,Atom.term,eval]

theorem atom_one (X : Table V d) : (Atom.one : Atom V).read X = 1 := by
  simp [Atom.read,Atom.term,eval]

theorem atom_bound (hx : Feasible F X) (a : Atom V) : ‖a.read X‖ ≤ 1 := by
  induction a with
  | one => rw [atom_one];exact (projection_one _).norm_le_one
  | var v => exact hx.norm v
  | rev v =>
    change ‖(X v)ᴴ‖ ≤ 1
    rw [l2_opNorm_conjTranspose]
    exact hx.norm _
  | neg a ih => rwa [atom_neg,norm_neg]

theorem contract_midpoint {A B : Square d} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖(2:ℂ)⁻¹ • (A+B)‖ ≤ 1 := by
  rw [norm_smul,norm_inv]
  norm_num
  linarith [norm_add_le A B]

theorem tree_bound (hx : Feasible F X) (r : Tree V) : ‖r.value X‖ ≤ 1 := by
  induction r with
  | leaf p => exact contract_midpoint (atom_bound hx _) (atom_bound hx _)
  | node a b ha hb => exact contract_midpoint ha hb

theorem record_value (X : Table V d) (a b c : Atom V) :
    eval X (Gate.record a b c).term = a.read X - b.read X * c.read X := by
  simp [Gate.term,Atom.read,eval,sub_eq_add_neg]

theorem root_value (X : Table V d) (p : Duo V) :
    eval X (Gate.root p).term = (2:ℂ) • midpoint p X := by
  rw [midpoint,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rfl

theorem mean_value (X : Table V d) (p q r : Duo V) :
    eval X (Gate.mean p q r).term =
      (4:ℂ) • (midpoint p X - (2:ℂ)⁻¹ • (midpoint q X + midpoint r X)) := by
  have h (p : Duo V) : eval X (pairExpr p) = (2:ℂ) • midpoint p X := root_value _ _
  simp only [Gate.term,eval,h, Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,
    neg_smul,one_smul,Matrix.neg_mul,Matrix.one_mul,Matrix.smul_mul,
    ← smul_add,smul_sub,smul_smul]
  norm_num
  abel

theorem rename_atom {Y : Table W d} (f : V → W) (he : ∀ i, Y (f i) = X i) (a : Atom V) :
    (a.rename f).read Y = a.read X := by
  induction a with
  | one => rw [Atom.rename,atom_one,atom_one]
  | var v => exact he v
  | rev v => exact congrArg Matrix.conjTranspose (he v)
  | neg a ih => rw [Atom.rename,atom_neg,atom_neg,ih]

theorem rename_pair {Y : Table W d} (f : V → W) (he : ∀ i, Y (f i) = X i) (p : Duo V) :
    midpoint (liftPair f p) Y = midpoint p X := by
  simp only [midpoint,liftPair,rename_atom f he]

theorem rename_gate {Y : Table W d} (f : V → W) (he : ∀ i, Y (f i) = X i) (r : Gate V) :
    eval Y (r.rename f).term = eval X r.term := by
  cases r with
  | record a b c => simp only [Gate.rename,record_value,rename_atom f he]
  | mean p q r => simp only [Gate.rename,mean_value,rename_pair f he]
  | root p => simp only [Gate.rename,root_value,rename_pair f he]

theorem rename_rows {Y : Table W d} (f : V → W) (he : ∀ i, Y (f i) = X i) (L : List (Gate V))
    (t : ℝ) : defects (L.map (Gate.rename f)) t Y = defects L t X := by
  simp only [defects,List.map_map,Function.comp_def,rename_gate f he]

theorem joined_feasible {Y : Table W d} (hx : Feasible F X) (hy : Feasible F Y) :
    Feasible F (joined X Y) := by
  rintro (v|w)
  · exact hx v
  · exact hy w

end BoundaryDomains.Short
