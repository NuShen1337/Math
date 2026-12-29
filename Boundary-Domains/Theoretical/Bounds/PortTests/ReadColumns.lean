import Theoretical.Bounds.PortTests.ColumnRows
import Theoretical.Bounds.PortTests.PortLift

/-! # Exact frame identities and the scalar tests that suffice for a trace bound -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

variable {u v : V}

theorem exact_entry
    (hg : Gram (fun u v => v ∈ H.adj u) (targetGram (splitFrame x)) (tolerance H e) g)
    {a b : V × Fin r} (hm : b ∈ H.adj a) (hf : H.fixed a b = true) :
    ⟪g a,g b⟫_ℝ = ((x a.1)ᴴ * x b.1) a.2 b.2 := by
  have h := hg.2 a b hm
  rw [frame_entry,tolerance,ite_eq_left hf] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem bundle_ortho (hl : lifts G H) (hx : ∀ u, (x u)ᴴ * x u = 1)
    (hg : Gram (fun u v => v ∈ H.adj u) (targetGram (splitFrame x)) (tolerance H e) g) :
    ∀ u, (bundle g u)ᴴ * bundle g u = 1 := by
  apply assemble_frame (r := fun _ : V => r) (g := fun a => g (a.1,a.2)) (fun _ => hg.1 _)
  intro u i j hne
  have hm : (u,j) ∈ H.adj (u,i) :=
    (test_iff hl).mpr ⟨fun h => hne (congrArg Prod.snd h.symm),.inl rfl⟩
  have hf : H.fixed (u,i) (u,j) = true := (is_hard hl).mpr (.inl rfl)
  simpa only [hx,Matrix.one_apply_ne hne] using exact_entry hg hm hf

theorem bundle_hard (hl : lifts G H)
    (hg : Gram (fun u v => v ∈ H.adj u) (targetGram (splitFrame x)) (tolerance H e) g)
    (hv : v ∈ G.adj u) (hf : G.fixed u v = true) :
    (bundle g u)ᴴ * bundle g v = (x u)ᴴ * x v := by
  ext i j
  rw [bundle_entry]
  have hm : (v,j) ∈ H.adj (u,i) := (test_iff hl).mpr
    ⟨fun h => adj_ne hv (congrArg Prod.fst h.symm),.inr ⟨hv,.inl hf⟩⟩
  exact exact_entry hg hm ((is_hard hl).mpr (.inr hf))

theorem diagonal_trace (hl : lifts G H) (he : 0 ≤ e)
    (hg : Gram (fun u v => v ∈ H.adj u) (targetGram (splitFrame x)) (tolerance H e) g)
    (hv : v ∈ G.adj u) (hf : (x u)ᴴ * x v = 1) :
    (r:ℝ)*(1-e) ≤ pair 1 ((bundle g u)ᴴ * bundle g v) := by
  apply sum_diagonal
  intro i
  have hm : (v,i) ∈ H.adj (u,i) := (test_iff hl).mpr
    ⟨fun h => adj_ne hv (congrArg Prod.fst h.symm),.inr ⟨hv,.inr rfl⟩⟩
  have h := hg.2 (u,i) (v,i) hm
  simp only [frame_entry,hf,Matrix.one_apply_eq] at h
  have hu : tolerance H e (u,i) (v,i) ≤ e := by unfold tolerance; split <;> linarith
  linarith [(abs_le.mp (h.trans hu)).1]

end BoundaryDomains.Bounds.Port
