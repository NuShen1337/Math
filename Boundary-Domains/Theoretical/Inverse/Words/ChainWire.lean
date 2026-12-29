import Statement.Inverse.Shortening.ChainData
import Theoretical.Inverse.Averages.MeanEstimate

/-! # One test for each recorded product -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

theorem empty_output (X : Table V d) (Y : Table (chain ([] : Wrd V)).Aux d) :
    (chain ([] : Wrd V)).output X Y = 1 := by
  exact atom_one (joined X Y)

theorem head_output (P : Network V) (a : Letter V) (X : Table V d)
    (A : Square d) (Y : Table P.Aux d) :
    (P.prepend a).output X (place A Y) = A := by
  rfl

theorem head_charge (P : Network V) (a : Letter V) (X : Table V d)
    (A : Square d) (Y : Table P.Aux d) (t : ℝ) :
    (P.prepend a).charge X (place A Y) t =
      badCount (A - (letter a).read X * P.output X Y) t + P.charge X Y t := by
  let f : V ⊕ P.Aux → V ⊕ (Unit ⊕ P.Aux) := tailWire
  let T := joined X (place A Y)
  have h : ∀ i, T (f i) = joined X Y i := by rintro (_|_) <;> rfl
  let R := Gate.record (.var (.inr (.inl ()))) ((letter a).rename Sum.inl)
    (P.result.1.rename f)
  have he : eval T R.term = A - (letter a).read X * P.output X Y := by
    unfold R
    rw [record_value,rename_atom f h,
      rename_atom (X := X) (Y := T) Sum.inl (fun _ => rfl)]
    rfl
  change badCount (eval T R.term) t + defects (P.rows.map (Gate.rename f)) t T = _
  rw [he,rename_rows f h]
  rfl

theorem head_decompose (P : Network V) (a : Letter V) (T : Table (P.prepend a).Aux d) :
    ∃ (A : Square d) (Y : Table P.Aux d), T = place A Y := by
  change Table (Unit ⊕ P.Aux) d at T
  refine ⟨T (.inl ()),fun i => T (.inr i),?_⟩
  funext i
  rcases i with (_|_) <;> rfl

theorem chain_size (w : Wrd V) :
    (chain w).rows.length = w.length ∧ Fintype.card (chain w).Aux = w.length := by
  induction w with
  | nil => exact ⟨rfl,Fintype.card_empty⟩
  | cons a w ih =>
    rw [chain,List.length_cons]
    constructor
    · simp [Network.prepend,ih]
    · change Fintype.card (Unit ⊕ (chain w).Aux) = _
      rw [Fintype.card_sum,Fintype.card_unit,ih.2,add_comm]

end BoundaryDomains.Short
