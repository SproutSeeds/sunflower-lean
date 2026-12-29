import DirectPrice
import Shannon.SunRelayD
import Mathlib.Tactic.Eval

/- Log prices for Eric Naslund's unchanged RelayD comparisons, verified afresh. -/
namespace Shannon.Flower.Wide.Direct.DirectRelayD
open Tangent Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000

def prices : List ℕ := [
  99999454451219192570,99999460361468813064,99999426657783349383,99999774996484038156,99998954564763402122,99998050221886884802,
  99997999181412631046,100010354107920147881,100001706431823295020,100002017601559389189,99999374972310080668,100004224587777647762,
  99999295646665034774,100003658860885155268,100000786997778896162,99999718125058978519,99999102469781280445,99999853068148382557,
  99999695702069760367,99999766044569566403,99999864237779845271,99998273746561520635,99997725096002359516,99984725962466698868,
  100011856612491314108,100015362586635052226,100026280901993812780]

def input := RelayD.rows.zip prices
example : prices.length = RelayD.rows.length := by decide +kernel
def result : Bill := asBill (eval% asData (DirectPrice.batch Relay.price samples input))
theorem verified : Checked samples result :=
  DirectPrice.check Relay.price samples Panel.relay input result (by decide +kernel)
#eval RelayD.result.debit - result.debit
end Shannon.Flower.Wide.Direct.DirectRelayD
