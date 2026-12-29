import Statement.Foundations.Oracle.OracleData

/-! # Closure of total recursive realizers -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Raw.oracle : Raw X X := by
  exact Nat.RecursiveIn.oracle _ (Set.mem_singleton _)

theorem Raw.of_computable {u : ℕ → ℕ} (h : Computable u) : Raw X u := by
  exact (Partrec.nat_iff.mp h).recursiveIn

theorem Raw.computable {u : ℕ → ℕ} (h : Raw Zero u) : Computable u := by
  apply Partrec.nat_iff.mpr
  apply Nat.RecursiveIn.partrec_of_oracle _ h
  intro w hw
  rw [Set.mem_singleton_iff.mp hw]
  exact Nat.Partrec.zero

theorem Raw.swap {u : ℕ → ℕ} (h : Raw Y u) (hY : Raw X Y) : Raw X u := by
  apply Nat.RecursiveIn.subst h
  intro w hw
  rw [Set.mem_singleton_iff.mp hw]
  exact hY

theorem Raw.comp {u v : ℕ → ℕ} (hu : Raw X u) (hv : Raw X v) :
    Raw X (fun i => u (v i)) := by
  exact (Nat.RecursiveIn.comp hu hv).of_eq_tot (fun i => by simp)

theorem Raw.pair {u v : ℕ → ℕ} (hu : Raw X u) (hv : Raw X v) :
    Raw X (fun i => Nat.pair (u i) (v i)) := by
  exact (Nat.RecursiveIn.pair hu hv).of_eq_tot (fun i => by simp [Seq.seq])

theorem Raw.left : Raw X (fun i => i.unpair.1) := by
  exact Nat.RecursiveIn.left

theorem Raw.right : Raw X (fun i => i.unpair.2) := by
  exact Nat.RecursiveIn.right

theorem Raw.prim {u v : ℕ → ℕ} {w : ℕ → ℕ → ℕ} (hw : Primrec₂ w)
    (hu : Raw X u) (hv : Raw X v) : Raw X (fun i => w (u i) (v i)) := by
  have hp : Raw X (Nat.unpaired w) :=
    Nat.Primrec.recursiveIn (Primrec₂.unpaired'.mpr hw)
  simpa [Nat.unpaired] using hp.comp (hu.pair hv)

end BoundaryDomains.Effective
