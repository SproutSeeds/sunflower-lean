import DirectPrice
import Shannon.SunRelayA
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged RelayA comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectRelayA
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  100029167425404196564,100021464953909645657,99999873492589189832,100004081927350475422,99999503473321973933,99999752116031283066,
  99999738109508103731,99999900209750031276,99999841752489248094,99999491175361504609,99998921536704338980,99999562197034805972,
  99999623075880145588,99999677726410901919]

def input := RelayA.rows.zip prices
example : prices.length = RelayA.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Relay.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Relay.price samples Panel.relay input result (by decide +kernel)
#eval RelayA.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectRelayA
