import DirectPrice
import Shannon.SunRelayC
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged RelayC comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectRelayC
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  99998585257078906723,99999577524919887915,99999563547120080208,99999729005768171843,99999766091667196016,99999604826132134204,
  99998332791744892535,99999711438863891324]

def input := RelayC.rows.zip prices
example : prices.length = RelayC.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Relay.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Relay.price samples Panel.relay input result (by decide +kernel)
#eval RelayC.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectRelayC
