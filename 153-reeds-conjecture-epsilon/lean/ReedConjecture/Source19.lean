import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1216 : Flags.Key := .hereditary (.pattern 4 15 6903) 10
theorem row1216_agrees : matchesRow row1216 key1216 = true := by decide +kernel
def key1217 : Flags.Key := .hereditary (.pattern 4 11 43391) 10
theorem row1217_agrees : matchesRow row1217 key1217 = true := by decide +kernel
def key1218 : Flags.Key := .square 2 1 1000 [0,94,31,-94,0,0,94,-31,-94,0,0,597,-352,-597,0,0,18,352,-18,0]
theorem row1218_agrees : matchesRow row1218 key1218 = true := by decide +kernel
def key1219 : Flags.Key := .square 2 1 1000 [0,-388,-52,388,0,0,-211,52,211,0,0,-65,545,65,0,0,32,-545,-32,0]
theorem row1219_agrees : matchesRow row1219 key1219 = true := by decide +kernel
def key1220 : Flags.Key := .hereditary (.pattern 4 13 15685) 8
theorem row1220_agrees : matchesRow row1220 key1220 = true := by decide +kernel
def key1221 : Flags.Key := .hereditary (.pattern 4 3 27243) 10
theorem row1221_agrees : matchesRow row1221 key1221 = true := by decide +kernel
def key1222 : Flags.Key := .square 2 1 1000 [-377,-41,59,-41,383,323,-42,59,-42,178,96,377,-84,377,-91,224,77,-84,77,-427]
theorem row1222_agrees : matchesRow row1222 key1222 = true := by decide +kernel
def key1223 : Flags.Key := .square 4 30 1000 [0,-43,-43,703,43,0,0,-34,43,0,0,-34,-703,34,34,0]
theorem row1223_agrees : matchesRow row1223 key1223 = true := by decide +kernel
def key1224 : Flags.Key := .square 2 0 1000 [0,-9,155,9,0,0,-659,-155,659,0,0,-81,25,81,0,0,186,-25,-186,0]
theorem row1224_agrees : matchesRow row1224 key1224 = true := by decide +kernel
def key1225 : Flags.Key := .square 4 15 1000 [-4,-581,-253,5,-253,5,-73,604,-154,165,-13,121,-13,121,-287,-40]
theorem row1225_agrees : matchesRow row1225 key1225 = true := by decide +kernel
def key1226 : Flags.Key := .square 4 12 1000 [-219,-194,-194,87,-194,87,549,74,-194,549,87,74,87,74,74,-383]
theorem row1226_agrees : matchesRow row1226 key1226 = true := by decide +kernel
def key1227 : Flags.Key := .square 2 1 1000 [-373,-36,137,-36,331,-132,316,137,316,179,12,147,146,147,-300,438,-50,146,-50,-298]
theorem row1227_agrees : matchesRow row1227 key1227 = true := by decide +kernel
def key1228 : Flags.Key := .square 2 1 1000 [-404,-31,75,-31,350,88,161,75,161,126,-408,214,163,214,194,406,-165,163,-165,-239]
theorem row1228_agrees : matchesRow row1228 key1228 = true := by decide +kernel
def key1229 : Flags.Key := .hereditary (.pattern 4 12 35223) 6
theorem row1229_agrees : matchesRow row1229 key1229 = true := by decide +kernel
def key1230 : Flags.Key := .square 2 1 1000 [-118,-89,195,-89,166,422,-57,195,-57,580,362,10,-56,10,-156,50,184,-56,184,-338]
theorem row1230_agrees : matchesRow row1230 key1230 = true := by decide +kernel
def key1231 : Flags.Key := .hereditary (.pattern 4 12 27647) 12
theorem row1231_agrees : matchesRow row1231 key1231 = true := by decide +kernel
def key1232 : Flags.Key := .hereditary (.pattern 4 13 6103) 10
theorem row1232_agrees : matchesRow row1232 key1232 = true := by decide +kernel
def key1233 : Flags.Key := .hereditary (.pattern 4 15 8179) 10
theorem row1233_agrees : matchesRow row1233 key1233 = true := by decide +kernel
def key1234 : Flags.Key := .hereditary (.pattern 4 13 63159) 12
theorem row1234_agrees : matchesRow row1234 key1234 = true := by decide +kernel
def key1235 : Flags.Key := .hereditary (.pattern 4 13 30369) 8
theorem row1235_agrees : matchesRow row1235 key1235 = true := by decide +kernel
def key1236 : Flags.Key := .hereditary (.pattern 4 31 31127) 10
theorem row1236_agrees : matchesRow row1236 key1236 = true := by decide +kernel
def key1237 : Flags.Key := .hereditary (.pattern 4 31 30855) 8
theorem row1237_agrees : matchesRow row1237 key1237 = true := by decide +kernel
def key1238 : Flags.Key := .hereditary (.pattern 4 3 5931) 8
theorem row1238_agrees : matchesRow row1238 key1238 = true := by decide +kernel
def key1239 : Flags.Key := .hereditary (.pattern 4 13 42879) 12
theorem row1239_agrees : matchesRow row1239 key1239 = true := by decide +kernel
def key1240 : Flags.Key := .square 2 0 1000 [-179,139,128,139,64,-422,54,128,54,186,528,-128,-104,-128,174,-499,119,-104,119,-182]
theorem row1240_agrees : matchesRow row1240 key1240 = true := by decide +kernel
def key1241 : Flags.Key := .hereditary (.pattern 4 3 24021) 10
theorem row1241_agrees : matchesRow row1241 key1241 = true := by decide +kernel
def key1242 : Flags.Key := .square 2 1 1000 [49,136,5,136,-121,-67,-16,5,-16,-654,167,14,-40,14,167,-577,-149,-40,-149,275]
theorem row1242_agrees : matchesRow row1242 key1242 = true := by decide +kernel
def key1243 : Flags.Key := .hereditary (.pattern 4 13 58719) 10
theorem row1243_agrees : matchesRow row1243 key1243 = true := by decide +kernel
def key1244 : Flags.Key := .hereditary (.pattern 4 15 64847) 10
theorem row1244_agrees : matchesRow row1244 key1244 = true := by decide +kernel
def key1245 : Flags.Key := .square 2 0 1000 [-177,164,7,164,65,-122,-336,7,-336,270,513,-95,-146,-95,8,-315,244,-146,244,-236]
theorem row1245_agrees : matchesRow row1245 key1245 = true := by decide +kernel
def key1246 : Flags.Key := .hereditary (.pattern 4 63 32213) 8
theorem row1246_agrees : matchesRow row1246 key1246 = true := by decide +kernel
def key1247 : Flags.Key := .hereditary (.pattern 4 1 63455) 14
theorem row1247_agrees : matchesRow row1247 key1247 = true := by decide +kernel
def key1248 : Flags.Key := .hereditary (.pattern 4 31 30603) 8
theorem row1248_agrees : matchesRow row1248 key1248 = true := by decide +kernel
def key1249 : Flags.Key := .square 0 0 1000 [-467,762,-262,-364]
theorem row1249_agrees : matchesRow row1249 key1249 = true := by decide +kernel
def key1250 : Flags.Key := .hereditary (.pattern 4 11 34687) 10
theorem row1250_agrees : matchesRow row1250 key1250 = true := by decide +kernel
def key1251 : Flags.Key := .hereditary (.pattern 4 31 10143) 8
theorem row1251_agrees : matchesRow row1251 key1251 = true := by decide +kernel
def key1252 : Flags.Key := .square 2 0 1000 [221,-177,117,-177,-20,-85,98,117,98,272,-637,52,104,52,-427,378,-28,104,-28,4]
theorem row1252_agrees : matchesRow row1252 key1252 = true := by decide +kernel
def key1253 : Flags.Key := .hereditary (.pattern 4 30 34687) 10
theorem row1253_agrees : matchesRow row1253 key1253 = true := by decide +kernel
def key1254 : Flags.Key := .hereditary (.pattern 4 30 36863) 12
theorem row1254_agrees : matchesRow row1254 key1254 = true := by decide +kernel
def key1255 : Flags.Key := .hereditary (.pattern 4 31 15583) 10
theorem row1255_agrees : matchesRow row1255 key1255 = true := by decide +kernel
def key1256 : Flags.Key := .hereditary (.pattern 4 15 4015) 10
theorem row1256_agrees : matchesRow row1256 key1256 = true := by decide +kernel
def key1257 : Flags.Key := .square 2 1 1000 [230,98,-110,98,-260,-221,103,-110,103,-511,227,-209,-92,-209,-266,-176,-177,-92,-177,430]
theorem row1257_agrees : matchesRow row1257 key1257 = true := by decide +kernel
def key1258 : Flags.Key := .hereditary (.pattern 4 31 8175) 10
theorem row1258_agrees : matchesRow row1258 key1258 = true := by decide +kernel
def key1259 : Flags.Key := .hereditary (.pattern 4 15 24461) 10
theorem row1259_agrees : matchesRow row1259 key1259 = true := by decide +kernel
def key1260 : Flags.Key := .hereditary (.pattern 4 15 16335) 12
theorem row1260_agrees : matchesRow row1260 key1260 = true := by decide +kernel
def key1261 : Flags.Key := .hereditary (.pattern 4 11 60495) 8
theorem row1261_agrees : matchesRow row1261 key1261 = true := by decide +kernel
def key1262 : Flags.Key := .hereditary (.pattern 4 30 8179) 10
theorem row1262_agrees : matchesRow row1262 key1262 = true := by decide +kernel
def key1263 : Flags.Key := .hereditary (.pattern 4 3 12247) 10
theorem row1263_agrees : matchesRow row1263 key1263 = true := by decide +kernel
def key1264 : Flags.Key := .hereditary (.pattern 4 13 26287) 10
theorem row1264_agrees : matchesRow row1264 key1264 = true := by decide +kernel
def key1265 : Flags.Key := .hereditary (.pattern 4 3 28539) 12
theorem row1265_agrees : matchesRow row1265 key1265 = true := by decide +kernel
def key1266 : Flags.Key := .hereditary (.pattern 4 11 36459) 8
theorem row1266_agrees : matchesRow row1266 key1266 = true := by decide +kernel
def key1267 : Flags.Key := .hereditary (.pattern 4 13 14451) 8
theorem row1267_agrees : matchesRow row1267 key1267 = true := by decide +kernel
def key1268 : Flags.Key := .hereditary (.pattern 4 11 31671) 12
theorem row1268_agrees : matchesRow row1268 key1268 = true := by decide +kernel
def key1269 : Flags.Key := .hereditary (.pattern 4 63 27063) 8
theorem row1269_agrees : matchesRow row1269 key1269 = true := by decide +kernel
def key1270 : Flags.Key := .hereditary (.pattern 4 7 5827) 8
theorem row1270_agrees : matchesRow row1270 key1270 = true := by decide +kernel
def key1271 : Flags.Key := .square 4 30 1000 [0,220,220,633,-220,0,0,33,-220,0,0,33,-633,-33,-33,0]
theorem row1271_agrees : matchesRow row1271 key1271 = true := by decide +kernel
def key1272 : Flags.Key := .square 4 13 1000 [0,-67,67,0,311,614,-13,-24,-311,13,-614,24,0,146,-146,0]
theorem row1272_agrees : matchesRow row1272 key1272 = true := by decide +kernel
def key1273 : Flags.Key := .square 4 12 1000 [-327,-70,-70,41,-70,41,568,150,-70,568,41,150,41,150,150,-362]
theorem row1273_agrees : matchesRow row1273 key1273 = true := by decide +kernel
def key1274 : Flags.Key := .square 4 3 1000 [-304,-6,-149,250,-149,250,718,9,-345,148,-25,11,-25,11,280,30]
theorem row1274_agrees : matchesRow row1274 key1274 = true := by decide +kernel
def key1275 : Flags.Key := .square 4 31 1000 [217,65,65,8,339,-57,-57,-487,339,-57,-57,-487,9,-335,-335,55]
theorem row1275_agrees : matchesRow row1275 key1275 = true := by decide +kernel
def key1276 : Flags.Key := .square 2 1 1000 [0,-355,21,355,0,0,-81,-21,81,0,0,-157,584,157,0,0,31,-584,-31,0]
theorem row1276_agrees : matchesRow row1276 key1276 = true := by decide +kernel
def key1277 : Flags.Key := .square 2 1 1000 [0,88,245,-88,0,0,42,-245,-42,0,0,578,-296,-578,0,0,92,296,-92,0]
theorem row1277_agrees : matchesRow row1277 key1277 = true := by decide +kernel
def key1278 : Flags.Key := .square 4 7 1000 [-70,298,-466,7,-466,7,259,56,-466,7,259,56,259,56,-213,7]
theorem row1278_agrees : matchesRow row1278 key1278 = true := by decide +kernel
def key1279 : Flags.Key := .square 2 1 1000 [403,3,-123,3,-402,-106,-61,-123,-61,-119,-139,-414,-71,-414,283,-111,60,-71,60,375]
theorem row1279_agrees : matchesRow row1279 key1279 = true := by decide +kernel
end Reed.Bitmap
