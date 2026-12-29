import Theoretical.Inverse.Joining.HubTransfer
import Theoretical.Inverse.Threads.ThreadConnection
import Theoretical.Inverse.Threads.ThreadDegree
import Theoretical.Inverse.Threads.ThreadGirth
import Theoretical.Inverse.Threads.ThreadTransfer
import Theoretical.Inverse.Joining.ComposeWindow

/-! # From an arbitrary finite graph to a connected subcubic one -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

theorem path_expansion [Fintype V] (G : SimpleGraph V) (hr : 0 < r) :
    ∃ (Y : Type) (_ : Fintype Y) (J : SimpleGraph Y) (k : ℕ) (B ρ : ℝ),
      J.Connected ∧ (∀ y, J.degree y ≤ 3) ∧ (r:ℕ∞) ≤ J.egirth ∧
        WindowTransfer G J k B ρ := by
  have hc := thread_connected (place r) (fan_connected G)
  have hd := thread_degree (fan G) hr
  have he := thread_wide r (fan G)
  have ht := compose_window (fan_transfer G) (thread_transfer (fan G) (place r))
  refine ⟨(V ⊕ Bool) × Site (span (V ⊕ Bool) r),inferInstance,
    thread (fan G) (place r),_,_,_,hc,?_,he,ht⟩
  exact hd

end BoundaryDomains.Cubic
