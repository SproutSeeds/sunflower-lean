import DirectPrice
import Shannon.SunRelayE
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged RelayE comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectRelayE
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  100041677395052418609,99999711332026386602,100004910062486234430,100007364640209915406,100021801255690015361,100000212898363890263,
  99999601182488857660,99999393796601695903,99993276308117293877,100002242461101769296,100003264828147499048,99999511248783688335,
  99999676470229218425]

def input := RelayE.rows.zip prices
example : prices.length = RelayE.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Relay.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Relay.price samples Panel.relay input result (by decide +kernel)
#eval RelayE.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectRelayE
