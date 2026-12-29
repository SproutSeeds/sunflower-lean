import DirectPrice
import Shannon.SunRelayF
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged RelayF comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectRelayF
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  99997690813101174300,100031220955408638095,100015502698502960443,99999869772854577706,100000797778816051545,100000833901401324567,
  99998004235366503929,99999712855806271510,99998475203848674841,99998372874014644341,99999824582973927700]

def input := RelayF.rows.zip prices
example : prices.length = RelayF.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Relay.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Relay.price samples Panel.relay input result (by decide +kernel)
#eval RelayF.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectRelayF
