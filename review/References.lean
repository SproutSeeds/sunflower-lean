import DirectGain
/- Numerical diagnostic only. Flatten the price outputs on Naslund's unchanged lists. -/
namespace Shannon.Flower.Wide.Diagnostic
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 320000000
def inspectGroup {α : Type} (price : Book → α → Quote) (l : List (ℕ × α)) : IO Unit := do
  for (w,a) in l do
    let r := match price samples a with
    | .amount p => p.ref
    | .idle => 0
    IO.println s!"{w} {r}"
#eval inspectGroup Basic.price Short.rows
#eval inspectGroup Move.price Products.rows
#eval inspectGroup Relay.price RelayA.rows
#eval inspectGroup Relay.price RelayB.rows
#eval inspectGroup Relay.price RelayC.rows
#eval inspectGroup Relay.price RelayD.rows
#eval inspectGroup Relay.price RelayE.rows
#eval inspectGroup Relay.price RelayF.rows
#eval inspectGroup Relay.price RelayG.rows
#eval inspectGroup Relay.price RelayH.rows
#eval inspectGroup Relay.price RelayI.rows
#eval inspectGroup Relay.price RelayJ.rows
#eval inspectGroup Layer.price Layers.rows
#eval inspectGroup Tile.price Tiles.rows
#eval inspectGroup NestPlan.price Nested.rows
end Shannon.Flower.Wide.Diagnostic
