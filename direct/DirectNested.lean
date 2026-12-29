import DirectPrice
import Shannon.SunLayouts
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged Nested comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectNested
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  100004065148936871085,99999819863100152154,99999791895874340499]

def input := Nested.rows.zip prices
example : prices.length = Nested.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch NestPlan.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check NestPlan.price samples Panel.nest input result (by decide +kernel)
#eval Nested.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectNested
