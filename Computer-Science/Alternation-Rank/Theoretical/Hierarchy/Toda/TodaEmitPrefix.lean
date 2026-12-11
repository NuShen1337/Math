import Theoretical.Hierarchy.Toda.TodaEmitShape

namespace NPOracle.TodaExistential.Emit

open BitEmit Network Quantifiers

variable {A : Type} {s : A → List Bool} {n : A → Nat} {q : A → Quantifiers}

/-- Recursive calls can receive the coordinates of an arbitrary copy.
The input of the enclosing writer must still be recoverable. -/
def Compiles (s : A → List Bool) (q : A → Quantifiers) : Prop :=
  ∀ ⦃B : Type⦄ ⦃t : B → List Bool⦄ (u : B → A), Writes t (fun v => s (u v)) →
    ∀ {X : B → Type} {addr : (v : B) → X v → Nat} {bits : B → List Bool} {off : B → Nat}
      {p : (v : B) → (Inputs (q (u v)) → X v) → UnboundedFormula (X v)},
    Writes t bits → Counts t off → Leaf t addr (fun v => q (u v)) p →
    Built t addr (fun v => auxOrder (q (u v)))
      (fun v => network (q (u v)) (p v) (read (q (u v)) (bits v) (off v)))

private theorem layer_copies (hn : Counts s n) (h : Shape s q) (ih : Compiles s q)
    {B : Type} {t : B → List Bool} (u : B → A) (hu : Writes t (fun v => s (u v)))
    {X : B → Type} {addr : (v : B) → X v → Nat} {bits : B → List Bool} {off : B → Nat}
    {p : (v : B) → (Fin (n (u v)) ⊕ Inputs (q (u v)) → X v) → UnboundedFormula (X v)}
    (hb : Writes t bits) (ho : Counts t off)
    (hp : Leaf t addr (fun v => .existsBits (n (u v)) (q (u v))) p) :
    Copies t addr (fun v => auxOrder (q (u v)))
      (fun v r x => network (q (u v)) (fun f => p v (Sum.elim x f)) r)
      (fun v => samples (n (u v)) (q (u v)) (bits v) (off v)) := by
  intro D d g hg i x hi hx
  have hsub := hu.pull g hg
  have width := h.resources.2.2.pull (fun z => u (g z)) hsub
  refine ih (fun z => u (g z)) hsub (p := fun z f => p (g z) (Sum.elim (x z) f))
    (hb.pull g hg) ((ho.pull g hg).add (width.mul hi)) ?_
  intro E e l hl f hf
  exact hp (fun z => g (l z)) (hg.pull l hl) (fun z => Sum.elim (x (l z)) (f z))
    (Routes.cons ((hn.pull (fun z => u (g z)) hsub).pull l hl) (hx.pull l hl) hf)

theorem Shape.build (h : Shape s q) : Compiles s q := by
  induction h with
  | done =>
    intro B t u hu X addr bits off p hb ho hp D d g hg base wire hbase lin
    exact Emit.direct (base := base) (hp g hg (fun _ => Empty.elim) Routes.empty)
  | ex hn h ih =>
    intro B t u hu X addr bits off p hb ho hp
    have copies := layer_copies hn h ih u hu hb ho hp
    obtain ⟨hw,hy,hc⟩ := (h.pull u hu).resources
    have m := hn.pull u hu
    have pos := ho.add (((Counts.constant t 2).mul (rounds_count m)).mul hc)
    simp only [read_ex]
    exact Copies.existential copies m hw hy hb pos
  | all hn h ih =>
    intro B t u hu X addr bits off p hb ho hp
    have copies := layer_copies hn h ih u hu hb ho hp
    obtain ⟨hw,hy,hc⟩ := (h.pull u hu).resources
    have m := hn.pull u hu
    have pos := ho.add (((Counts.constant t 2).mul (rounds_count m)).mul hc)
    simp only [read_all]
    exact Copies.universal copies m hw hy hb pos

end NPOracle.TodaExistential.Emit
