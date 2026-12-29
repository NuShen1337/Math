import Paper.Inverse.Readers.ReaderBlocks

/-! # Simultaneous realization on every base and private frame -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {R K : Type} {D : Layout R K} {P : Table (Site R K) d}

theorem install_fits (D : Layout R K) {X : K → Table Axis d} {Y : R → Table NewAnswer d}
    (hx : ∀ k, Clique (X k))
    (hy : ∀ r, Fits .complex Reader.edge 0 (combine (D.pair r) (X (D.host r)) (Y r))) :
    Fits .complex D.edge 0 (install X Y) := by
  constructor
  · rintro (⟨k,i⟩|⟨r,q,a⟩)
    · exact (hx k).proj i
    · have hv := (hy r).proj (.inl (q.1,a))
      rw [combine_other] at hv
      exact hv
  · exact fun _ _ _ => trivial
  · rintro x y (⟨k,i,j,hij,rfl,rfl⟩|⟨r,i,j,he,rfl,rfl⟩)
    · exact norm_le_zero_iff.mpr ((hx k).orth i j hij)
    · have hv := hy r
      rw [← install_reader D X Y r] at hv
      exact hv.edge i j he

theorem fill_layout (D : Layout R K) (B : K → Axes (11*m) m) (h : ∀ k, Orthogonal (B k))
    (U : R → Forms.Frame m) :
    ∃ T : Table (Site R K) (11*m), Fits .complex D.edge 0 T ∧
      (∀ k i, T (rail k i) = spaces (B k) i) ∧
      (∀ r s, T (port r s) =
        axisGraph (B (D.host r)) (D.pair r).src (D.pair r).dst (U r).val s) ∧
      ∀ b, totalRank (T ∘ D.label b) = 11*m := by
  choose Y hy hs hf using fun r => attach_reader (D.pair r) (h (D.host r)) (U r)
  let X (k) := spaces (B k)
  refine ⟨install X Y,install_fits D (fun k => (h k).clique) hy,
    fun _ _ => rfl,hs,?_⟩
  rintro (k|⟨r,q⟩)
  · rw [D.base_score]
    exact (h k).full
  · rw [Layout.label,← Function.comp_assoc,install_reader]
    exact hf r q.1

end BoundaryDomains.Compiler
