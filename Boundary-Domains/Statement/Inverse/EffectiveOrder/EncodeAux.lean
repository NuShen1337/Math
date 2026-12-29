import Statement.Inverse.EffectiveOrder.DecideRuns

/-! # Numbering auxiliary wires from the product chains and the binary tree -/

namespace BoundaryDomains.Short

variable {V I : Type}

@[instance_reducible] def chainCode : (w : Wrd V) → Encodable (chain w).Aux
  | [] => inferInstanceAs (Encodable Empty)
  | _ :: w => by
    letI := chainCode w
    exact inferInstanceAs (Encodable (Unit ⊕ (chain w).Aux))

@[instance_reducible] def treeCode : (t : Tree V) → Encodable t.network.Aux
  | .leaf _ => inferInstanceAs (Encodable Empty)
  | .node x y => by
    letI := treeCode x
    letI := treeCode y
    exact inferInstanceAs (Encodable (Bool ⊕ x.network.Aux ⊕ y.network.Aux))

@[instance_reducible] def bundleCode [Encodable I] (S : I → Network V) (code : ∀ i, Encodable (S i).Aux) :
    Encodable (Bundle S) := by
  letI := code
  unfold Bundle
  infer_instance

@[instance_reducible] def productCode [Encodable I] (S : I → Term V) : Encodable (Bundle (chains S)) :=
  bundleCode (chains S) fun i => chainCode (S i).2

def averageTree [Encodable I] [Fintype I] [IndexOrder I] [DecidableEq V] (S : I → Term V) :
    Tree (V ⊕ Bundle (chains S)) := by
  letI := productCode S
  letI := Encodable.decidableEqOfEncodable (Bundle (chains S))
  exact runTree (depth (multiplicity S)) (padded (multiplicity S) (leaves S))

def rowCircuit [DecidableEq V] (f : Program.Expr V) :=
  finish (averageTree (terms f)).network (aggregate (chains (terms f)))

@[instance_reducible] def rowCircuitCode [DecidableEq V] (f : Program.Expr V) : Encodable (rowCircuit f).Aux := by
  letI := productCode (terms f)
  letI := treeCode (averageTree (terms f))
  exact inferInstanceAs (Encodable (Bundle (chains (terms f)) ⊕ (averageTree (terms f)).network.Aux))

end BoundaryDomains.Short
