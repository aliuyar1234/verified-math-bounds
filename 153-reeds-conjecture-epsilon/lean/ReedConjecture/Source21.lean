import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1344 : Flags.Key := .square 2 0 1000 [-180,146,-273,146,94,-16,-223,-273,-223,10,511,47,-81,47,326,-531,12,-81,12,-19]
theorem row1344_agrees : matchesRow row1344 key1344 = true := by decide +kernel
def key1345 : Flags.Key := .square 2 0 1000 [194,-148,286,-148,-38,226,-337,286,-337,-45,-566,-20,38,-20,-16,347,101,38,101,84]
theorem row1345_agrees : matchesRow row1345 key1345 = true := by decide +kernel
def key1346 : Flags.Key := .hereditary (.pattern 4 3 32127) 12
theorem row1346_agrees : matchesRow row1346 key1346 = true := by decide +kernel
def key1347 : Flags.Key := .hereditary (.pattern 4 13 46831) 12
theorem row1347_agrees : matchesRow row1347 key1347 = true := by decide +kernel
def key1348 : Flags.Key := .hereditary (.pattern 4 13 14079) 12
theorem row1348_agrees : matchesRow row1348 key1348 = true := by decide +kernel
def key1349 : Flags.Key := .hereditary (.pattern 4 15 56687) 10
theorem row1349_agrees : matchesRow row1349 key1349 = true := by decide +kernel
def key1350 : Flags.Key := .hereditary (.pattern 4 13 64639) 12
theorem row1350_agrees : matchesRow row1350 key1350 = true := by decide +kernel
def key1351 : Flags.Key := .hereditary (.pattern 4 7 34783) 10
theorem row1351_agrees : matchesRow row1351 key1351 = true := by decide +kernel
def key1352 : Flags.Key := .hereditary (.pattern 4 11 44651) 8
theorem row1352_agrees : matchesRow row1352 key1352 = true := by decide +kernel
def key1353 : Flags.Key := .hereditary (.pattern 4 3 60987) 10
theorem row1353_agrees : matchesRow row1353 key1353 = true := by decide +kernel
def key1354 : Flags.Key := .hereditary (.pattern 4 11 51759) 8
theorem row1354_agrees : matchesRow row1354 key1354 = true := by decide +kernel
def key1355 : Flags.Key := .hereditary (.pattern 4 7 32491) 12
theorem row1355_agrees : matchesRow row1355 key1355 = true := by decide +kernel
def key1356 : Flags.Key := .hereditary (.pattern 4 13 5855) 10
theorem row1356_agrees : matchesRow row1356 key1356 = true := by decide +kernel
def key1357 : Flags.Key := .hereditary (.pattern 4 0 49151) 14
theorem row1357_agrees : matchesRow row1357 key1357 = true := by decide +kernel
def key1358 : Flags.Key := .square 2 1 100 [0,7,20,-7,0,0,61,-20,-61,0,0,-8,4,8,0,0,27,-4,-27,0]
theorem row1358_agrees : matchesRow row1358 key1358 = true := by decide +kernel
def key1359 : Flags.Key := .hereditary (.pattern 4 1 40959) 15
theorem row1359_agrees : matchesRow row1359 key1359 = true := by decide +kernel
def key1360 : Flags.Key := .square 2 0 1000 [0,-10,-625,10,0,0,102,625,-102,0,0,280,74,-280,0,0,122,-74,-122,0]
theorem row1360_agrees : matchesRow row1360 key1360 = true := by decide +kernel
def key1361 : Flags.Key := .square 2 1 1000 [0,-241,-101,241,0,0,-192,101,192,0,0,-438,448,438,0,0,-45,-448,45,0]
theorem row1361_agrees : matchesRow row1361 key1361 = true := by decide +kernel
def key1362 : Flags.Key := .square 4 3 1000 [-136,-13,-333,232,-333,232,642,-63,-407,115,-74,68,-74,68,192,-11]
theorem row1362_agrees : matchesRow row1362 key1362 = true := by decide +kernel
def key1363 : Flags.Key := .square 4 12 1000 [312,99,99,-70,99,-70,-471,-191,99,-471,-70,-191,-70,-191,-191,504]
theorem row1363_agrees : matchesRow row1363 key1363 = true := by decide +kernel
def key1364 : Flags.Key := .square 4 1 1000 [0,-248,248,0,0,410,-410,0,0,410,-410,0,0,-320,320,0]
theorem row1364_agrees : matchesRow row1364 key1364 = true := by decide +kernel
def key1365 : Flags.Key := .square 4 15 1000 [166,-620,-162,-157,-162,-157,-130,413,-282,170,-302,29,-302,29,-55,-51]
theorem row1365_agrees : matchesRow row1365 key1365 = true := by decide +kernel
def key1366 : Flags.Key := .square 4 1 1000 [0,0,0,0,634,-199,-199,-136,-634,199,199,136,0,0,0,0]
theorem row1366_agrees : matchesRow row1366 key1366 = true := by decide +kernel
def key1367 : Flags.Key := .square 2 1 1000 [-358,-97,168,-97,369,1,238,168,238,-132,139,71,150,71,-91,592,-95,150,-95,-279]
theorem row1367_agrees : matchesRow row1367 key1367 = true := by decide +kernel
def key1368 : Flags.Key := .square 4 1 1000 [-291,173,173,328,586,0,0,-85,586,0,0,-85,68,-142,-142,-28]
theorem row1368_agrees : matchesRow row1368 key1368 = true := by decide +kernel
def key1369 : Flags.Key := .square 2 1 1000 [429,-16,-94,-16,-377,200,-238,-94,-238,-128,321,-240,12,-240,10,-379,155,12,155,274]
theorem row1369_agrees : matchesRow row1369 key1369 = true := by decide +kernel
def key1370 : Flags.Key := .hereditary (.pattern 4 31 31223) 10
theorem row1370_agrees : matchesRow row1370 key1370 = true := by decide +kernel
def key1371 : Flags.Key := .square 2 1 1000 [0,276,-191,-276,0,0,376,191,-376,0,0,275,-397,-275,0,0,-111,397,111,0]
theorem row1371_agrees : matchesRow row1371 key1371 = true := by decide +kernel
def key1372 : Flags.Key := .square 2 0 1000 [-260,163,-10,163,120,-49,94,-10,94,270,730,26,-93,26,92,-228,-280,-93,-280,58]
theorem row1372_agrees : matchesRow row1372 key1372 = true := by decide +kernel
def key1373 : Flags.Key := .hereditary (.pattern 4 12 40953) 12
theorem row1373_agrees : matchesRow row1373 key1373 = true := by decide +kernel
def key1374 : Flags.Key := .square 2 1 1000 [-310,-158,161,-158,325,168,114,161,114,355,197,245,133,245,-10,359,130,133,130,-400]
theorem row1374_agrees : matchesRow row1374 key1374 = true := by decide +kernel
def key1375 : Flags.Key := .hereditary (.pattern 4 13 60543) 12
theorem row1375_agrees : matchesRow row1375 key1375 = true := by decide +kernel
def key1376 : Flags.Key := .hereditary (.pattern 4 15 9871) 8
theorem row1376_agrees : matchesRow row1376 key1376 = true := by decide +kernel
def key1377 : Flags.Key := .square 2 0 1000 [-174,105,-201,105,102,-124,284,-201,284,110,494,76,-23,76,-111,-618,-34,-23,-34,-122]
theorem row1377_agrees : matchesRow row1377 key1377 = true := by decide +kernel
def key1378 : Flags.Key := .hereditary (.pattern 4 11 60987) 8
theorem row1378_agrees : matchesRow row1378 key1378 = true := by decide +kernel
def key1379 : Flags.Key := .square 2 1 1000 [253,143,-122,143,-317,-364,-143,-122,-143,-210,-56,-38,-362,-38,233,-357,50,-362,50,305]
theorem row1379_agrees : matchesRow row1379 key1379 = true := by decide +kernel
def key1380 : Flags.Key := .hereditary (.pattern 4 13 24405) 10
theorem row1380_agrees : matchesRow row1380 key1380 = true := by decide +kernel
def key1381 : Flags.Key := .hereditary (.pattern 4 12 57343) 14
theorem row1381_agrees : matchesRow row1381 key1381 = true := by decide +kernel
def key1382 : Flags.Key := .hereditary (.pattern 4 11 63535) 8
theorem row1382_agrees : matchesRow row1382 key1382 = true := by decide +kernel
def key1383 : Flags.Key := .square 2 1 1000 [-72,5,35,5,-16,-190,316,35,316,-369,-456,-33,34,-33,384,219,-292,34,-292,205]
theorem row1383_agrees : matchesRow row1383 key1383 = true := by decide +kernel
def key1384 : Flags.Key := .hereditary (.pattern 4 11 36473) 8
theorem row1384_agrees : matchesRow row1384 key1384 = true := by decide +kernel
def key1385 : Flags.Key := .hereditary (.pattern 4 3 38703) 10
theorem row1385_agrees : matchesRow row1385 key1385 = true := by decide +kernel
def key1386 : Flags.Key := .hereditary (.pattern 4 15 24501) 10
theorem row1386_agrees : matchesRow row1386 key1386 = true := by decide +kernel
def key1387 : Flags.Key := .square 2 0 1000 [-191,172,-333,172,137,105,-259,-333,-259,38,544,45,-108,45,178,-381,-94,-108,-94,-7]
theorem row1387_agrees : matchesRow row1387 key1387 = true := by decide +kernel
def key1388 : Flags.Key := .hereditary (.pattern 4 30 4079) 10
theorem row1388_agrees : matchesRow row1388 key1388 = true := by decide +kernel
def key1389 : Flags.Key := .hereditary (.pattern 4 15 12175) 10
theorem row1389_agrees : matchesRow row1389 key1389 = true := by decide +kernel
def key1390 : Flags.Key := .hereditary (.pattern 4 13 34639) 8
theorem row1390_agrees : matchesRow row1390 key1390 = true := by decide +kernel
def key1391 : Flags.Key := .hereditary (.pattern 4 31 16125) 10
theorem row1391_agrees : matchesRow row1391 key1391 = true := by decide +kernel
def key1392 : Flags.Key := .hereditary (.pattern 4 11 44637) 8
theorem row1392_agrees : matchesRow row1392 key1392 = true := by decide +kernel
def key1393 : Flags.Key := .hereditary (.pattern 4 12 39675) 10
theorem row1393_agrees : matchesRow row1393 key1393 = true := by decide +kernel
def key1394 : Flags.Key := .hereditary (.pattern 4 15 8183) 12
theorem row1394_agrees : matchesRow row1394 key1394 = true := by decide +kernel
def key1395 : Flags.Key := .hereditary (.pattern 4 11 44111) 8
theorem row1395_agrees : matchesRow row1395 key1395 = true := by decide +kernel
def key1396 : Flags.Key := .hereditary (.pattern 4 13 63103) 12
theorem row1396_agrees : matchesRow row1396 key1396 = true := by decide +kernel
def key1397 : Flags.Key := .hereditary (.pattern 4 31 27031) 8
theorem row1397_agrees : matchesRow row1397 key1397 = true := by decide +kernel
def key1398 : Flags.Key := .split (.pattern 4 63 60040) 50 false true true
theorem row1398_agrees : matchesRow row1398 key1398 = true := by decide +kernel
def key1399 : Flags.Key := .square 4 30 1000 [0,-126,-126,-662,126,0,0,123,126,0,0,123,662,-123,-123,0]
theorem row1399_agrees : matchesRow row1399 key1399 = true := by decide +kernel
def key1400 : Flags.Key := .square 2 1 1000 [483,-53,-142,-53,-465,72,-34,-142,-34,95,244,-264,40,-264,-123,-259,205,40,205,346]
theorem row1400_agrees : matchesRow row1400 key1400 = true := by decide +kernel
def key1401 : Flags.Key := .square 2 0 1000 [-52,2,-121,2,131,-70,-437,-121,-437,-377,142,113,14,113,324,-278,295,14,295,-140]
theorem row1401_agrees : matchesRow row1401 key1401 = true := by decide +kernel
def key1402 : Flags.Key := .square 4 15 1000 [295,463,183,-132,183,-132,-77,-744,-98,-27,-41,33,-41,33,89,-117]
theorem row1402_agrees : matchesRow row1402 key1402 = true := by decide +kernel
def key1403 : Flags.Key := .square 4 3 1000 [60,332,324,-250,324,-250,-593,55,147,-281,76,42,76,42,-51,278]
theorem row1403_agrees : matchesRow row1403 key1403 = true := by decide +kernel
def key1404 : Flags.Key := .square 4 30 1000 [0,335,335,-519,-335,0,0,-60,-335,0,0,-60,519,60,60,0]
theorem row1404_agrees : matchesRow row1404 key1404 = true := by decide +kernel
def key1405 : Flags.Key := .square 2 1 1000 [-444,21,43,21,318,-66,164,43,164,-294,29,292,-118,292,432,319,-82,-118,-82,-228]
theorem row1405_agrees : matchesRow row1405 key1405 = true := by decide +kernel
def key1406 : Flags.Key := .square 2 1 1000 [-217,27,50,27,139,-367,51,50,51,-462,-353,164,24,164,475,263,-214,24,-214,87]
theorem row1406_agrees : matchesRow row1406 key1406 = true := by decide +kernel
def key1407 : Flags.Key := .hereditary (.pattern 4 13 4863) 10
theorem row1407_agrees : matchesRow row1407 key1407 = true := by decide +kernel
end Reed.Bitmap
