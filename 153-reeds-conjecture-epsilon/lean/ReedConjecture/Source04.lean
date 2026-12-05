import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key256 : Flags.Key := .square 2 1 1000 [0,-108,-40,108,0,0,-210,40,210,0,0,-510,163,510,0,0,395,-163,-395,0]
theorem row256_agrees : matchesRow row256 key256 = true := by decide +kernel
def key257 : Flags.Key := .hereditary (.pattern 4 3 38719) 10
theorem row257_agrees : matchesRow row257 key257 = true := by decide +kernel
def key258 : Flags.Key := .square 2 1 1000 [-66,114,143,114,-1,-418,-60,143,-60,-685,-76,-63,53,-63,395,-269,-59,53,-59,153]
theorem row258_agrees : matchesRow row258 key258 = true := by decide +kernel
def key259 : Flags.Key := .square 4 3 1000 [50,49,455,-177,455,-177,-625,47,159,-103,59,-167,59,-167,-139,90]
theorem row259_agrees : matchesRow row259 key259 = true := by decide +kernel
def key260 : Flags.Key := .square 2 0 1000 [0,-105,27,105,0,0,-635,-27,635,0,0,151,217,-151,0,0,124,-217,-124,0]
theorem row260_agrees : matchesRow row260 key260 = true := by decide +kernel
def key261 : Flags.Key := .square 2 1 1000 [312,14,-117,14,-349,200,54,-117,54,-177,297,-342,-80,-342,280,-409,-20,-80,-20,307]
theorem row261_agrees : matchesRow row261 key261 = true := by decide +kernel
def key262 : Flags.Key := .square 2 0 1000 [-62,-11,-211,-11,157,-251,164,-211,164,539,189,179,105,179,-427,193,-256,105,-256,-48]
theorem row262_agrees : matchesRow row262 key262 = true := by decide +kernel
def key263 : Flags.Key := .square 2 1 1000 [-269,-12,-123,-12,298,-97,-199,-123,-199,218,-185,212,106,212,169,550,177,106,177,-363]
theorem row263_agrees : matchesRow row263 key263 = true := by decide +kernel
def key264 : Flags.Key := .hereditary (.pattern 4 3 56533) 8
theorem row264_agrees : matchesRow row264 key264 = true := by decide +kernel
def key265 : Flags.Key := .hereditary (.pattern 4 30 34703) 8
theorem row265_agrees : matchesRow row265 key265 = true := by decide +kernel
def key266 : Flags.Key := .hereditary (.pattern 4 15 50047) 10
theorem row266_agrees : matchesRow row266 key266 = true := by decide +kernel
def key267 : Flags.Key := .hereditary (.pattern 4 12 59799) 8
theorem row267_agrees : matchesRow row267 key267 = true := by decide +kernel
def key268 : Flags.Key := .hereditary (.pattern 4 7 38507) 8
theorem row268_agrees : matchesRow row268 key268 = true := by decide +kernel
def key269 : Flags.Key := .hereditary (.pattern 4 3 15767) 8
theorem row269_agrees : matchesRow row269 key269 = true := by decide +kernel
def key270 : Flags.Key := .hereditary (.pattern 4 13 3951) 10
theorem row270_agrees : matchesRow row270 key270 = true := by decide +kernel
def key271 : Flags.Key := .square 2 1 1000 [347,95,2,95,-346,-97,-128,2,-128,220,-132,-217,-193,-217,-18,-633,7,-193,7,251]
theorem row271_agrees : matchesRow row271 key271 = true := by decide +kernel
def key272 : Flags.Key := .hereditary (.pattern 4 15 57279) 14
theorem row272_agrees : matchesRow row272 key272 = true := by decide +kernel
def key273 : Flags.Key := .square 0 0 1000 [591,-805,-42,29]
theorem row273_agrees : matchesRow row273 key273 = true := by decide +kernel
def key274 : Flags.Key := .hereditary (.pattern 4 11 38911) 14
theorem row274_agrees : matchesRow row274 key274 = true := by decide +kernel
def key275 : Flags.Key := .hereditary (.pattern 4 11 33067) 6
theorem row275_agrees : matchesRow row275 key275 = true := by decide +kernel
def key276 : Flags.Key := .hereditary (.pattern 4 12 35839) 12
theorem row276_agrees : matchesRow row276 key276 = true := by decide +kernel
def key277 : Flags.Key := .square 2 1 1000 [-322,99,5,99,185,-434,109,5,109,-72,-357,338,-77,338,212,285,-251,-77,-251,62]
theorem row277_agrees : matchesRow row277 key277 = true := by decide +kernel
def key278 : Flags.Key := .hereditary (.pattern 4 11 16343) 12
theorem row278_agrees : matchesRow row278 key278 = true := by decide +kernel
def key279 : Flags.Key := .hereditary (.pattern 4 13 57663) 8
theorem row279_agrees : matchesRow row279 key279 = true := by decide +kernel
def key280 : Flags.Key := .hereditary (.pattern 4 3 10903) 8
theorem row280_agrees : matchesRow row280 key280 = true := by decide +kernel
def key281 : Flags.Key := .hereditary (.pattern 4 15 55667) 8
theorem row281_agrees : matchesRow row281 key281 = true := by decide +kernel
def key282 : Flags.Key := .hereditary (.pattern 4 15 32407) 10
theorem row282_agrees : matchesRow row282 key282 = true := by decide +kernel
def key283 : Flags.Key := .hereditary (.pattern 4 13 32767) 14
theorem row283_agrees : matchesRow row283 key283 = true := by decide +kernel
def key284 : Flags.Key := .hereditary (.pattern 4 63 26767) 6
theorem row284_agrees : matchesRow row284 key284 = true := by decide +kernel
def key285 : Flags.Key := .hereditary (.pattern 4 11 59947) 6
theorem row285_agrees : matchesRow row285 key285 = true := by decide +kernel
def key286 : Flags.Key := .square 2 1 1000 [0,233,-217,-233,0,0,-267,217,267,0,0,396,-260,-396,0,0,-321,260,321,0]
theorem row286_agrees : matchesRow row286 key286 = true := by decide +kernel
def key287 : Flags.Key := .square 2 1 1000 [-431,5,-8,5,322,90,12,-8,12,-102,-238,370,-96,370,325,462,10,-96,10,-153]
theorem row287_agrees : matchesRow row287 key287 = true := by decide +kernel
def key288 : Flags.Key := .hereditary (.pattern 4 63 3823) 6
theorem row288_agrees : matchesRow row288 key288 = true := by decide +kernel
def key289 : Flags.Key := .hereditary (.pattern 4 63 28415) 8
theorem row289_agrees : matchesRow row289 key289 = true := by decide +kernel
def key290 : Flags.Key := .hereditary (.pattern 4 15 12239) 10
theorem row290_agrees : matchesRow row290 key290 = true := by decide +kernel
def key291 : Flags.Key := .hereditary (.pattern 4 15 40951) 12
theorem row291_agrees : matchesRow row291 key291 = true := by decide +kernel
def key292 : Flags.Key := .hereditary (.pattern 4 31 30975) 10
theorem row292_agrees : matchesRow row292 key292 = true := by decide +kernel
def key293 : Flags.Key := .square 0 0 1000 [541,-817,193,54]
theorem row293_agrees : matchesRow row293 key293 = true := by decide +kernel
def key294 : Flags.Key := .hereditary (.pattern 4 3 54741) 8
theorem row294_agrees : matchesRow row294 key294 = true := by decide +kernel
def key295 : Flags.Key := .hereditary (.pattern 4 31 2303) 8
theorem row295_agrees : matchesRow row295 key295 = true := by decide +kernel
def key296 : Flags.Key := .hereditary (.pattern 4 13 863) 8
theorem row296_agrees : matchesRow row296 key296 = true := by decide +kernel
def key297 : Flags.Key := .hereditary (.pattern 4 13 31911) 10
theorem row297_agrees : matchesRow row297 key297 = true := by decide +kernel
def key298 : Flags.Key := .hereditary (.pattern 4 31 61815) 10
theorem row298_agrees : matchesRow row298 key298 = true := by decide +kernel
def key299 : Flags.Key := .hereditary (.pattern 4 13 29363) 8
theorem row299_agrees : matchesRow row299 key299 = true := by decide +kernel
def key300 : Flags.Key := .hereditary (.pattern 4 13 29623) 10
theorem row300_agrees : matchesRow row300 key300 = true := by decide +kernel
def key301 : Flags.Key := .hereditary (.pattern 4 7 33599) 8
theorem row301_agrees : matchesRow row301 key301 = true := by decide +kernel
def key302 : Flags.Key := .hereditary (.pattern 4 11 35183) 8
theorem row302_agrees : matchesRow row302 key302 = true := by decide +kernel
def key303 : Flags.Key := .hereditary (.pattern 4 3 11159) 8
theorem row303_agrees : matchesRow row303 key303 = true := by decide +kernel
def key304 : Flags.Key := .hereditary (.pattern 4 63 26879) 8
theorem row304_agrees : matchesRow row304 key304 = true := by decide +kernel
def key305 : Flags.Key := .square 2 0 1000 [165,-115,381,-115,-86,224,-193,381,-193,-43,-518,-97,15,-97,48,455,-77,15,-77,107]
theorem row305_agrees : matchesRow row305 key305 = true := by decide +kernel
def key306 : Flags.Key := .hereditary (.pattern 4 3 53119) 12
theorem row306_agrees : matchesRow row306 key306 = true := by decide +kernel
def key307 : Flags.Key := .hereditary (.pattern 4 7 56661) 8
theorem row307_agrees : matchesRow row307 key307 = true := by decide +kernel
def key308 : Flags.Key := .hereditary (.pattern 4 15 55165) 10
theorem row308_agrees : matchesRow row308 key308 = true := by decide +kernel
def key309 : Flags.Key := .square 2 0 1000 [202,-129,-15,-129,-86,301,-239,-15,-239,-136,-627,43,42,43,-240,87,336,42,336,-56]
theorem row309_agrees : matchesRow row309 key309 = true := by decide +kernel
def key310 : Flags.Key := .hereditary (.pattern 4 3 61035) 10
theorem row310_agrees : matchesRow row310 key310 = true := by decide +kernel
def key311 : Flags.Key := .split (.pattern 4 63 59528) 35 false true true
theorem row311_agrees : matchesRow row311 key311 = true := by decide +kernel
def key312 : Flags.Key := .hereditary (.pattern 4 15 17021) 6
theorem row312_agrees : matchesRow row312 key312 = true := by decide +kernel
def key313 : Flags.Key := .hereditary (.pattern 4 13 51039) 10
theorem row313_agrees : matchesRow row313 key313 = true := by decide +kernel
def key314 : Flags.Key := .hereditary (.pattern 4 13 46003) 8
theorem row314_agrees : matchesRow row314 key314 = true := by decide +kernel
def key315 : Flags.Key := .square 2 1 1000 [505,-86,-92,-86,-385,289,-5,-92,-5,21,-206,-306,16,-306,50,-464,24,16,24,178]
theorem row315_agrees : matchesRow row315 key315 = true := by decide +kernel
def key316 : Flags.Key := .hereditary (.pattern 4 15 57255) 12
theorem row316_agrees : matchesRow row316 key316 = true := by decide +kernel
def key317 : Flags.Key := .hereditary (.pattern 4 13 61875) 8
theorem row317_agrees : matchesRow row317 key317 = true := by decide +kernel
def key318 : Flags.Key := .hereditary (.pattern 4 15 27007) 8
theorem row318_agrees : matchesRow row318 key318 = true := by decide +kernel
def key319 : Flags.Key := .hereditary (.pattern 4 11 39283) 8
theorem row319_agrees : matchesRow row319 key319 = true := by decide +kernel
end Reed.Bitmap
