import DirectPrice
import Shannon.SunLayouts
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged Layers comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectLayers
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  100136699688108934791,100006019333000448225,100000050085177822644,99999950692153869155,99999970076761620772,99999900222739959484,
  99999988296636438325,99999988134886404648,99999988130775172688]

def input := Layers.rows.zip prices
example : prices.length = Layers.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Layer.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Layer.price samples Panel.layer input result (by decide +kernel)
#eval Layers.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectLayers
