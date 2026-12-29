import Theoretical.Foundations.Oracle.BasicRun

/-! # Primitive recursion on a coded state -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Raw.steps {u v : ℕ → ℕ} (hu : Raw X u) (hv : Raw X v) :
    Raw X (fun i => Nat.rec (u i.unpair.1)
      (fun j z => v (Nat.pair i.unpair.1 (Nat.pair j z))) i.unpair.2) := by
  refine (Nat.RecursiveIn.prec hu hv).of_eq_tot fun i => ?_
  dsimp only [Part.bind_eq_bind]
  induction i.unpair.2 with
  | zero => simp
  | succ m ih =>
    simp only [Part.mem_bind_iff, Part.mem_some_iff]
    exact ⟨_,ih,rfl⟩

theorem Run.steps {T : A → ℕ → B} {step : A × ℕ × B → B}
    (hz : Run X (fun a => T a 0)) (hs : Run X step)
    (he : ∀ a j, T a (j+1) = step (a,j,T a j)) :
    Run X (fun p : A × ℕ => T p.1 p.2) := by
  obtain ⟨u,hu,su⟩ := hz
  obtain ⟨v,hv,sv⟩ := hs
  refine ⟨_,hu.steps hv,fun i => ?_⟩
  change read (Nat.rec (u i.unpair.1)
    (fun j z => v (Nat.pair i.unpair.1 (Nat.pair j z))) i.unpair.2) =
      T (read i.unpair.1) i.unpair.2
  induction i.unpair.2 with
  | zero => exact su _
  | succ m ih =>
    dsimp only
    rw [sv,he]
    apply congrArg step
    simp only [show ∀ (a b : ℕ), (read (Nat.pair a b) : A × ℕ × B) =
      (read a, read b) from fun a b => by
        change (read (Nat.pair a b).unpair.1,read (Nat.pair a b).unpair.2) = _
        rw [Nat.unpair_pair]]
    change (_, (Nat.pair m _).unpair.1,read (Nat.pair m _).unpair.2) = _
    rw [Nat.unpair_pair]
    exact congrArg (fun w => (read i.unpair.1,m,w)) ih

theorem Run.loop {T : A → ℕ → B} {step : A × ℕ × B → B} {u : A → ℕ}
    (hu : Run X u) (hz : Run X (fun a => T a 0)) (hs : Run X step)
    (he : ∀ a j, T a (j+1) = step (a,j,T a j)) :
    Run X (fun a => T a (u a)) := by
  exact (Run.steps hz hs he).comp (Run.id.pair hu)

end BoundaryDomains.Effective
