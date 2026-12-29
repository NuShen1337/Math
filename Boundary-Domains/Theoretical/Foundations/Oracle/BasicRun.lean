import Theoretical.Foundations.Oracle.BasicRaw

/-! # Typed composition and change of oracle -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

theorem Run.ext {h : A → B} (hf : Run X f) (he : ∀ a, f a = h a) :
    Run X h := by
  rw [← funext he]
  exact hf

theorem Run.iff_raw {u : ℕ → ℕ} : Run X u ↔ Raw X u := by
  constructor
  · rintro ⟨w,hw,h⟩
    have eq : w = u := funext h
    rwa [← eq]
  · intro h
    exact ⟨u,h,fun _ => rfl⟩

theorem Run.of_computable {u : ℕ → ℕ} (hu : Computable u) : Run X u := by
  exact iff_raw.mpr (.of_computable hu)

theorem Run.computable {u : ℕ → ℕ} (hu : Run Zero u) : Computable u := by
  exact (iff_raw.mp hu).computable

theorem Run.oracle : Run X X := by
  exact iff_raw.mpr Raw.oracle

theorem Run.swap (hf : Run Y f) (hY : Run X Y) : Run X f := by
  obtain ⟨F,hF,rF⟩ := hf
  exact ⟨F,hF.swap (iff_raw.mp hY),rF⟩

theorem Run.id : Run X (@id A) := by
  exact ⟨_root_.id, .of_computable Computable.id, fun _ => rfl⟩

theorem Run.const (b : B) : Run X (fun _ : A => b) := by
  obtain ⟨i,hi⟩ := Alphabet.onto b
  exact ⟨fun _ => i, .of_computable (Computable.const i), fun _ => hi⟩

theorem Run.lift (hf : Run Zero f) : Run X f := by
  exact hf.swap (.const 0)

theorem Run.comp {h : B → C} (hh : Run X h) (hf : Run X f) :
    Run X (fun a => h (f a)) := by
  obtain ⟨u,hu,su⟩ := hh
  obtain ⟨v,hv,sv⟩ := hf
  exact ⟨_,hu.comp hv,fun i => (su (v i)).trans (congrArg h (sv i))⟩

theorem Run.pair (hf : Run X f) (hg : Run X g) :
    Run X (fun a => (f a, g a)) := by
  obtain ⟨u,hu,su⟩ := hf
  obtain ⟨v,hv,sv⟩ := hg
  refine ⟨_,hu.pair hv,fun i => ?_⟩
  change (read (Nat.pair (u i) (v i)).unpair.1,read (Nat.pair (u i) (v i)).unpair.2) = _
  rw [Nat.unpair_pair]
  exact Prod.ext (su i) (sv i)

theorem Run.fst : Run X (@Prod.fst A B) := by
  exact ⟨_,Raw.left,fun _ => rfl⟩

theorem Run.snd : Run X (@Prod.snd A B) := by
  exact ⟨_,Raw.right,fun _ => rfl⟩

theorem Run.left {h : A → B × C} (hh : Run X h) :
    Run X (fun a => (h a).1) := by
  exact Run.fst.comp hh

theorem Run.right {h : A → B × C} (hh : Run X h) :
    Run X (fun a => (h a).2) := by
  exact Run.snd.comp hh

theorem Run.decode : Run X (read : ℕ → A) := by
  exact ⟨_root_.id, .of_computable Computable.id, fun _ => rfl⟩

theorem Run.codes : Run X (fun i : ℕ => f (read i)) ↔ Run X f := by
  exact ⟨fun h => h,fun h => h⟩

theorem Run.eval {h : A → ℕ} (hh : Run X h) :
    Run X (fun a => X (h a)) := by
  exact Run.oracle.comp hh

theorem Run.uncurry {h : A → B → C} (hh : Run X (fun p : A × B => h p.1 p.2))
    {u : D → A} {v : D → B} (hu : Run X u) (hv : Run X v) :
    Run X (fun d => h (u d) (v d)) := by
  exact hh.comp (hu.pair hv)

theorem Run.prim {u v : A → ℕ} {w : ℕ → ℕ → ℕ} (hw : Primrec₂ w)
    (hu : Run X u) (hv : Run X v) : Run X (fun i => w (u i) (v i)) := by
  obtain ⟨i,hi,si⟩ := hu
  obtain ⟨j,hj,sj⟩ := hv
  exact ⟨_,Raw.prim hw hi hj,fun n => congrArg₂ w (si n) (sj n)⟩

end BoundaryDomains.Effective
