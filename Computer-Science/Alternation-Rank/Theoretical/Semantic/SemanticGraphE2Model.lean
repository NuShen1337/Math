import Theoretical.Semantic.SemanticGraphModel

/-! Model-level query language for E2 (`SignExistsAny`). -/

namespace NPOracle.SemanticGraph

/-- Combined signed-edge existence language: `true :: q` queries `SignExistsPos`,
`false :: q` queries `SignExistsNeg`. -/
def SignExistsAny : List Bool → Prop
  | true :: rest => SignExistsPos rest
  | false :: rest => SignExistsNeg rest
  | [] => False

end NPOracle.SemanticGraph
