import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1280 : Flags.Key := .square 4 15 1000 [-121,-526,-170,-189,-170,-189,32,631,-37,264,76,63,76,63,-298,-36]
theorem row1280_agrees : matchesRow row1280 key1280 = true := by decide +kernel
def key1281 : Flags.Key := .square 2 1 1000 [401,66,-83,66,-341,-145,-159,-83,-159,-315,214,-253,-130,-253,-167,-334,-83,-130,-83,411]
theorem row1281_agrees : matchesRow row1281 key1281 = true := by decide +kernel
def key1282 : Flags.Key := .hereditary (.pattern 4 13 8183) 12
theorem row1282_agrees : matchesRow row1282 key1282 = true := by decide +kernel
def key1283 : Flags.Key := .square 2 1 1000 [-286,-133,213,-133,250,256,-33,213,-33,334,352,342,97,342,-16,219,166,97,166,-265]
theorem row1283_agrees : matchesRow row1283 key1283 = true := by decide +kernel
def key1284 : Flags.Key := .square 2 1 1000 [244,146,-150,146,-292,-227,-301,-150,-301,-20,19,-32,-217,-32,323,-522,83,-217,83,217]
theorem row1284_agrees : matchesRow row1284 key1284 = true := by decide +kernel
def key1285 : Flags.Key := .square 2 1 1000 [0,269,-149,-269,0,0,402,149,-402,0,0,393,-275,-393,0,0,-117,275,117,0]
theorem row1285_agrees : matchesRow row1285 key1285 = true := by decide +kernel
def key1286 : Flags.Key := .hereditary (.pattern 4 31 7915) 8
theorem row1286_agrees : matchesRow row1286 key1286 = true := by decide +kernel
def key1287 : Flags.Key := .square 2 1 1000 [-354,13,71,13,263,-402,108,71,108,66,-229,52,83,52,-7,719,-25,83,-25,-124]
theorem row1287_agrees : matchesRow row1287 key1287 = true := by decide +kernel
def key1288 : Flags.Key := .hereditary (.pattern 4 31 14219) 8
theorem row1288_agrees : matchesRow row1288 key1288 = true := by decide +kernel
def key1289 : Flags.Key := .square 2 1 1000 [317,31,-212,31,-303,-6,-170,-212,-170,35,430,-119,199,-119,-178,-504,124,199,124,218]
theorem row1289_agrees : matchesRow row1289 key1289 = true := by decide +kernel
def key1290 : Flags.Key := .hereditary (.pattern 4 15 17279) 8
theorem row1290_agrees : matchesRow row1290 key1290 = true := by decide +kernel
def key1291 : Flags.Key := .square 0 0 1000 [-427,727,-249,-477]
theorem row1291_agrees : matchesRow row1291 key1291 = true := by decide +kernel
def key1292 : Flags.Key := .square 2 0 1000 [-124,107,-448,107,-6,-172,139,-448,139,182,353,145,-54,145,-43,-461,157,-54,157,-150]
theorem row1292_agrees : matchesRow row1292 key1292 = true := by decide +kernel
def key1293 : Flags.Key := .hereditary (.pattern 4 31 62259) 10
theorem row1293_agrees : matchesRow row1293 key1293 = true := by decide +kernel
def key1294 : Flags.Key := .hereditary (.pattern 4 31 63351) 12
theorem row1294_agrees : matchesRow row1294 key1294 = true := by decide +kernel
def key1295 : Flags.Key := .hereditary (.pattern 4 11 35187) 8
theorem row1295_agrees : matchesRow row1295 key1295 = true := by decide +kernel
def key1296 : Flags.Key := .square 2 0 1000 [-212,148,-237,148,164,-7,53,-237,53,0,607,70,-67,70,176,-429,-281,-67,-281,72]
theorem row1296_agrees : matchesRow row1296 key1296 = true := by decide +kernel
def key1297 : Flags.Key := .hereditary (.pattern 4 12 41399) 8
theorem row1297_agrees : matchesRow row1297 key1297 = true := by decide +kernel
def key1298 : Flags.Key := .hereditary (.pattern 4 31 26527) 8
theorem row1298_agrees : matchesRow row1298 key1298 = true := by decide +kernel
def key1299 : Flags.Key := .hereditary (.pattern 4 13 34415) 10
theorem row1299_agrees : matchesRow row1299 key1299 = true := by decide +kernel
def key1300 : Flags.Key := .hereditary (.pattern 4 13 4959) 8
theorem row1300_agrees : matchesRow row1300 key1300 = true := by decide +kernel
def key1301 : Flags.Key := .hereditary (.pattern 4 1 59327) 14
theorem row1301_agrees : matchesRow row1301 key1301 = true := by decide +kernel
def key1302 : Flags.Key := .hereditary (.pattern 4 15 16367) 12
theorem row1302_agrees : matchesRow row1302 key1302 = true := by decide +kernel
def key1303 : Flags.Key := .square 2 1 1000 [-318,-8,-122,-8,211,-157,339,-122,339,-112,-125,161,-17,161,125,625,-202,-17,-202,-50]
theorem row1303_agrees : matchesRow row1303 key1303 = true := by decide +kernel
def key1304 : Flags.Key := .hereditary (.pattern 4 3 27863) 10
theorem row1304_agrees : matchesRow row1304 key1304 = true := by decide +kernel
def key1305 : Flags.Key := .hereditary (.pattern 4 12 57013) 10
theorem row1305_agrees : matchesRow row1305 key1305 = true := by decide +kernel
def key1306 : Flags.Key := .hereditary (.pattern 4 11 33643) 8
theorem row1306_agrees : matchesRow row1306 key1306 = true := by decide +kernel
def key1307 : Flags.Key := .hereditary (.pattern 4 13 8827) 8
theorem row1307_agrees : matchesRow row1307 key1307 = true := by decide +kernel
def key1308 : Flags.Key := .hereditary (.pattern 4 7 38807) 10
theorem row1308_agrees : matchesRow row1308 key1308 = true := by decide +kernel
def key1309 : Flags.Key := .hereditary (.pattern 4 63 27039) 8
theorem row1309_agrees : matchesRow row1309 key1309 = true := by decide +kernel
def key1310 : Flags.Key := .hereditary (.pattern 4 3 12079) 10
theorem row1310_agrees : matchesRow row1310 key1310 = true := by decide +kernel
def key1311 : Flags.Key := .hereditary (.pattern 4 7 7911) 10
theorem row1311_agrees : matchesRow row1311 key1311 = true := by decide +kernel
def key1312 : Flags.Key := .hereditary (.pattern 4 7 14691) 8
theorem row1312_agrees : matchesRow row1312 key1312 = true := by decide +kernel
def key1313 : Flags.Key := .hereditary (.pattern 4 13 4731) 8
theorem row1313_agrees : matchesRow row1313 key1313 = true := by decide +kernel
def key1314 : Flags.Key := .hereditary (.pattern 4 3 15231) 12
theorem row1314_agrees : matchesRow row1314 key1314 = true := by decide +kernel
def key1315 : Flags.Key := .hereditary (.pattern 4 11 44653) 8
theorem row1315_agrees : matchesRow row1315 key1315 = true := by decide +kernel
def key1316 : Flags.Key := .hereditary (.pattern 4 7 65407) 14
theorem row1316_agrees : matchesRow row1316 key1316 = true := by decide +kernel
def key1317 : Flags.Key := .square 2 1 100 [0,22,-53,-22,0,0,-35,53,35,0,0,12,-19,-12,0,0,-1,19,1,0]
theorem row1317_agrees : matchesRow row1317 key1317 = true := by decide +kernel
def key1318 : Flags.Key := .square 4 30 1000 [0,-1,-1,664,1,0,0,-172,1,0,0,-172,-664,172,172,0]
theorem row1318_agrees : matchesRow row1318 key1318 = true := by decide +kernel
def key1319 : Flags.Key := .split (.pattern 4 11 32896) 18 false true true
theorem row1319_agrees : matchesRow row1319 key1319 = true := by decide +kernel
def key1320 : Flags.Key := .square 2 1 1000 [-473,8,77,8,450,149,158,77,158,2,-385,100,125,100,-15,378,-162,125,-162,-308]
theorem row1320_agrees : matchesRow row1320 key1320 = true := by decide +kernel
def key1321 : Flags.Key := .hereditary (.pattern 4 1 63355) 12
theorem row1321_agrees : matchesRow row1321 key1321 = true := by decide +kernel
def key1322 : Flags.Key := .square 4 12 1000 [290,-6,-6,-74,-6,-74,-470,-168,-6,-470,-74,-168,-74,-168,-168,582]
theorem row1322_agrees : matchesRow row1322 key1322 = true := by decide +kernel
def key1323 : Flags.Key := .square 4 15 1000 [311,499,207,-162,207,-162,77,-531,20,-109,-218,-23,-218,-23,-91,-333]
theorem row1323_agrees : matchesRow row1323 key1323 = true := by decide +kernel
def key1324 : Flags.Key := .square 2 1 1000 [0,-419,71,419,0,0,-361,-71,361,0,0,-144,410,144,0,0,11,-410,-11,0]
theorem row1324_agrees : matchesRow row1324 key1324 = true := by decide +kernel
def key1325 : Flags.Key := .square 2 0 1000 [-10,21,346,21,23,-13,-344,346,-344,525,33,-186,-42,-186,-192,365,26,-42,26,-42]
theorem row1325_agrees : matchesRow row1325 key1325 = true := by decide +kernel
def key1326 : Flags.Key := .square 4 3 1000 [335,139,121,-378,121,-378,-609,-168,-23,-100,119,-154,119,-154,-254,51]
theorem row1326_agrees : matchesRow row1326 key1326 = true := by decide +kernel
def key1327 : Flags.Key := .square 2 0 1000 [0,52,-359,-52,0,0,573,359,-573,0,0,81,-55,-81,0,0,-175,55,175,0]
theorem row1327_agrees : matchesRow row1327 key1327 = true := by decide +kernel
def key1328 : Flags.Key := .square 4 30 1000 [0,-410,-410,403,410,0,0,22,410,0,0,22,-403,-22,-22,0]
theorem row1328_agrees : matchesRow row1328 key1328 = true := by decide +kernel
def key1329 : Flags.Key := .square 2 1 1000 [0,154,116,-154,0,0,256,-116,-256,0,0,326,-537,-326,0,0,57,537,-57,0]
theorem row1329_agrees : matchesRow row1329 key1329 = true := by decide +kernel
def key1330 : Flags.Key := .square 2 1 1000 [403,65,-103,65,-419,6,-48,-103,-48,-266,17,-153,-66,-153,-125,-524,-31,-66,-31,458]
theorem row1330_agrees : matchesRow row1330 key1330 = true := by decide +kernel
def key1331 : Flags.Key := .square 2 1 1000 [152,35,44,35,-279,-184,87,44,87,-179,-321,-147,88,-147,664,-222,-127,88,-127,357]
theorem row1331_agrees : matchesRow row1331 key1331 = true := by decide +kernel
def key1332 : Flags.Key := .square 2 0 1000 [-246,152,116,152,9,103,-85,116,-85,224,697,-74,-58,-74,277,-443,-7,-58,-7,119]
theorem row1332_agrees : matchesRow row1332 key1332 = true := by decide +kernel
def key1333 : Flags.Key := .square 2 1 1000 [-242,-94,-46,-94,164,26,413,-46,413,-73,-244,162,110,162,105,584,-166,110,-166,-54]
theorem row1333_agrees : matchesRow row1333 key1333 = true := by decide +kernel
def key1334 : Flags.Key := .square 2 0 1000 [43,-58,-351,-58,-36,69,-53,-351,-53,605,-130,230,75,230,-155,-341,200,75,200,-113]
theorem row1334_agrees : matchesRow row1334 key1334 = true := by decide +kernel
def key1335 : Flags.Key := .square 2 1 1000 [445,-32,-30,-32,-338,156,-221,-30,-221,-246,204,-377,-119,-377,14,-215,153,-119,153,233]
theorem row1335_agrees : matchesRow row1335 key1335 = true := by decide +kernel
def key1336 : Flags.Key := .split (.pattern 4 63 59560) 50 false true true
theorem row1336_agrees : matchesRow row1336 key1336 = true := by decide +kernel
def key1337 : Flags.Key := .square 2 0 1000 [221,-148,63,-148,-122,297,178,63,178,-327,-646,55,37,55,56,239,-177,37,-177,277]
theorem row1337_agrees : matchesRow row1337 key1337 = true := by decide +kernel
def key1338 : Flags.Key := .hereditary (.pattern 4 15 50559) 10
theorem row1338_agrees : matchesRow row1338 key1338 = true := by decide +kernel
def key1339 : Flags.Key := .hereditary (.pattern 4 31 15861) 10
theorem row1339_agrees : matchesRow row1339 key1339 = true := by decide +kernel
def key1340 : Flags.Key := .square 2 1 1000 [-385,-117,166,-117,369,197,318,166,318,65,-12,272,148,272,-16,295,-79,148,-79,-313]
theorem row1340_agrees : matchesRow row1340 key1340 = true := by decide +kernel
def key1341 : Flags.Key := .hereditary (.pattern 4 15 56663) 10
theorem row1341_agrees : matchesRow row1341 key1341 = true := by decide +kernel
def key1342 : Flags.Key := .square 2 1 1000 [-41,110,-106,110,-58,-382,263,-106,263,-590,-205,-15,-75,-15,241,49,-267,-75,-267,243]
theorem row1342_agrees : matchesRow row1342 key1342 = true := by decide +kernel
def key1343 : Flags.Key := .hereditary (.pattern 4 15 60751) 10
theorem row1343_agrees : matchesRow row1343 key1343 = true := by decide +kernel
end Reed.Bitmap
