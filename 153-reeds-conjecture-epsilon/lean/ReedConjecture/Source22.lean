import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1408 : Flags.Key := .square 2 1 1000 [317,144,-228,144,-355,-266,-206,-228,-206,-91,-225,-172,14,-172,201,-338,-124,14,-124,410]
theorem row1408_agrees : matchesRow row1408 key1408 = true := by decide +kernel
def key1409 : Flags.Key := .square 2 0 1000 [-207,177,-34,177,51,61,-58,-34,-58,-164,594,-145,-68,-145,409,-418,-180,-68,-180,202]
theorem row1409_agrees : matchesRow row1409 key1409 = true := by decide +kernel
def key1410 : Flags.Key := .hereditary (.pattern 4 15 7863) 10
theorem row1410_agrees : matchesRow row1410 key1410 = true := by decide +kernel
def key1411 : Flags.Key := .square 2 1 1000 [382,65,-47,65,-317,8,-97,-47,-97,-145,234,-121,-113,-121,-274,-633,-79,-113,-79,321]
theorem row1411_agrees : matchesRow row1411 key1411 = true := by decide +kernel
def key1412 : Flags.Key := .square 2 1 1000 [0,201,-7,-201,0,0,204,7,-204,0,0,435,-478,-435,0,0,-11,478,11,0]
theorem row1412_agrees : matchesRow row1412 key1412 = true := by decide +kernel
def key1413 : Flags.Key := .square 2 0 1000 [-156,133,-126,133,-43,139,-151,-126,-151,-529,439,-30,-76,-30,479,-282,76,-76,76,187]
theorem row1413_agrees : matchesRow row1413 key1413 = true := by decide +kernel
def key1414 : Flags.Key := .square 2 1 1000 [325,151,-215,151,-296,-251,-218,-215,-218,75,19,-287,-271,-287,-225,-247,19,-271,19,284]
theorem row1414_agrees : matchesRow row1414 key1414 = true := by decide +kernel
def key1415 : Flags.Key := .square 2 1 1000 [0,324,-285,-324,0,0,345,285,-345,0,0,-227,-377,227,0,0,-23,377,23,0]
theorem row1415_agrees : matchesRow row1415 key1415 = true := by decide +kernel
def key1416 : Flags.Key := .square 2 1 1000 [347,67,-46,67,-345,-13,-275,-46,-275,146,161,-281,-145,-281,304,-391,209,-145,209,127]
theorem row1416_agrees : matchesRow row1416 key1416 = true := by decide +kernel
def key1417 : Flags.Key := .hereditary (.pattern 4 31 23487) 10
theorem row1417_agrees : matchesRow row1417 key1417 = true := by decide +kernel
def key1418 : Flags.Key := .square 2 1 1000 [-203,-74,-30,-74,244,156,10,-30,10,638,86,272,7,272,-280,265,64,7,64,-378]
theorem row1418_agrees : matchesRow row1418 key1418 = true := by decide +kernel
def key1419 : Flags.Key := .square 2 0 1000 [249,-155,217,-155,-210,230,153,217,153,74,-700,-95,67,-95,-30,274,-38,67,-38,224]
theorem row1419_agrees : matchesRow row1419 key1419 = true := by decide +kernel
def key1420 : Flags.Key := .hereditary (.pattern 4 13 22109) 8
theorem row1420_agrees : matchesRow row1420 key1420 = true := by decide +kernel
def key1421 : Flags.Key := .square 0 0 1000 [-414,735,-448,-297]
theorem row1421_agrees : matchesRow row1421 key1421 = true := by decide +kernel
def key1422 : Flags.Key := .hereditary (.pattern 4 7 64895) 14
theorem row1422_agrees : matchesRow row1422 key1422 = true := by decide +kernel
def key1423 : Flags.Key := .square 4 12 1000 [-154,-293,-293,122,-293,122,527,-60,-293,527,122,-60,122,-60,-60,47]
theorem row1423_agrees : matchesRow row1423 key1423 = true := by decide +kernel
def key1424 : Flags.Key := .hereditary (.pattern 4 7 7155) 10
theorem row1424_agrees : matchesRow row1424 key1424 = true := by decide +kernel
def key1425 : Flags.Key := .hereditary (.pattern 4 11 33583) 8
theorem row1425_agrees : matchesRow row1425 key1425 = true := by decide +kernel
def key1426 : Flags.Key := .hereditary (.pattern 4 3 65147) 12
theorem row1426_agrees : matchesRow row1426 key1426 = true := by decide +kernel
def key1427 : Flags.Key := .hereditary (.pattern 4 63 27543) 8
theorem row1427_agrees : matchesRow row1427 key1427 = true := by decide +kernel
def key1428 : Flags.Key := .square 0 0 1000 [-420,724,-341,-428]
theorem row1428_agrees : matchesRow row1428 key1428 = true := by decide +kernel
def key1429 : Flags.Key := .hereditary (.pattern 4 11 23479) 12
theorem row1429_agrees : matchesRow row1429 key1429 = true := by decide +kernel
def key1430 : Flags.Key := .hereditary (.pattern 4 15 8117) 10
theorem row1430_agrees : matchesRow row1430 key1430 = true := by decide +kernel
def key1431 : Flags.Key := .hereditary (.pattern 4 3 61079) 10
theorem row1431_agrees : matchesRow row1431 key1431 = true := by decide +kernel
def key1432 : Flags.Key := .hereditary (.pattern 4 13 4095) 12
theorem row1432_agrees : matchesRow row1432 key1432 = true := by decide +kernel
def key1433 : Flags.Key := .hereditary (.pattern 4 31 27007) 8
theorem row1433_agrees : matchesRow row1433 key1433 = true := by decide +kernel
def key1434 : Flags.Key := .hereditary (.pattern 4 3 54591) 10
theorem row1434_agrees : matchesRow row1434 key1434 = true := by decide +kernel
def key1435 : Flags.Key := .hereditary (.pattern 4 13 14283) 10
theorem row1435_agrees : matchesRow row1435 key1435 = true := by decide +kernel
def key1436 : Flags.Key := .hereditary (.pattern 4 12 24155) 10
theorem row1436_agrees : matchesRow row1436 key1436 = true := by decide +kernel
def key1437 : Flags.Key := .hereditary (.pattern 4 3 61399) 12
theorem row1437_agrees : matchesRow row1437 key1437 = true := by decide +kernel
def key1438 : Flags.Key := .hereditary (.pattern 4 7 555) 6
theorem row1438_agrees : matchesRow row1438 key1438 = true := by decide +kernel
def key1439 : Flags.Key := .hereditary (.pattern 4 12 43499) 10
theorem row1439_agrees : matchesRow row1439 key1439 = true := by decide +kernel
def key1440 : Flags.Key := .hereditary (.pattern 4 12 65279) 14
theorem row1440_agrees : matchesRow row1440 key1440 = true := by decide +kernel
def key1441 : Flags.Key := .square 4 30 1000 [0,380,380,460,-380,0,0,0,-380,0,0,0,-460,0,0,0]
theorem row1441_agrees : matchesRow row1441 key1441 = true := by decide +kernel
def key1442 : Flags.Key := .square 2 1 1000 [0,63,-26,-63,0,0,-557,26,557,0,0,-313,194,313,0,0,-223,-194,223,0]
theorem row1442_agrees : matchesRow row1442 key1442 = true := by decide +kernel
def key1443 : Flags.Key := .square 2 1 1000 [23,-26,-95,-26,24,202,95,-95,95,754,45,-60,68,-60,-532,134,-122,68,-122,-53]
theorem row1443_agrees : matchesRow row1443 key1443 = true := by decide +kernel
def key1444 : Flags.Key := .hereditary (.pattern 4 11 38509) 8
theorem row1444_agrees : matchesRow row1444 key1444 = true := by decide +kernel
def key1445 : Flags.Key := .square 2 1 1000 [0,-278,-68,278,0,0,-311,68,311,0,0,-367,411,367,0,0,132,-411,-132,0]
theorem row1445_agrees : matchesRow row1445 key1445 = true := by decide +kernel
def key1446 : Flags.Key := .square 4 1 1000 [0,-247,247,0,0,382,-382,0,0,382,-382,0,0,-383,383,0]
theorem row1446_agrees : matchesRow row1446 key1446 = true := by decide +kernel
def key1447 : Flags.Key := .square 4 7 1000 [153,77,-428,-26,-428,-26,312,-27,-428,-26,312,-27,312,-27,-340,-99]
theorem row1447_agrees : matchesRow row1447 key1447 = true := by decide +kernel
def key1448 : Flags.Key := .square 2 1 1000 [286,148,18,148,-347,-84,25,18,25,9,218,-290,-266,-290,-151,-421,-136,-266,-136,387]
theorem row1448_agrees : matchesRow row1448 key1448 = true := by decide +kernel
def key1449 : Flags.Key := .hereditary (.pattern 4 31 23519) 10
theorem row1449_agrees : matchesRow row1449 key1449 = true := by decide +kernel
def key1450 : Flags.Key := .square 2 1 1000 [0,-323,63,323,0,0,-526,-63,526,0,0,-18,322,18,0,0,-105,-322,105,0]
theorem row1450_agrees : matchesRow row1450 key1450 = true := by decide +kernel
def key1451 : Flags.Key := .square 4 15 1000 [-230,-410,-179,-162,-179,-162,-131,774,42,34,54,88,54,88,140,-46]
theorem row1451_agrees : matchesRow row1451 key1451 = true := by decide +kernel
def key1452 : Flags.Key := .square 4 3 1000 [-269,23,-261,266,-261,266,653,217,-195,258,63,33,63,33,126,-213]
theorem row1452_agrees : matchesRow row1452 key1452 = true := by decide +kernel
def key1453 : Flags.Key := .square 2 1 1000 [276,59,-116,59,-268,103,-92,-116,-92,-582,47,-137,65,-137,158,-545,32,65,32,282]
theorem row1453_agrees : matchesRow row1453 key1453 = true := by decide +kernel
def key1454 : Flags.Key := .square 2 1 1000 [-239,-130,295,-130,207,198,84,295,84,320,-126,198,61,198,555,129,30,61,30,-328]
theorem row1454_agrees : matchesRow row1454 key1454 = true := by decide +kernel
def key1455 : Flags.Key := .split (.pattern 4 63 61056) 50 false true true
theorem row1455_agrees : matchesRow row1455 key1455 = true := by decide +kernel
def key1456 : Flags.Key := .square 0 0 1000 [-377,688,-344,-516]
theorem row1456_agrees : matchesRow row1456 key1456 = true := by decide +kernel
def key1457 : Flags.Key := .square 2 1 1000 [-305,-78,47,-78,381,175,147,47,147,325,108,214,99,214,-198,323,-35,99,-35,-545]
theorem row1457_agrees : matchesRow row1457 key1457 = true := by decide +kernel
def key1458 : Flags.Key := .square 2 1 1000 [0,226,-225,-226,0,0,-140,225,140,0,0,542,-281,-542,0,0,-78,281,78,0]
theorem row1458_agrees : matchesRow row1458 key1458 = true := by decide +kernel
def key1459 : Flags.Key := .square 2 1 1000 [-299,-73,145,-73,254,-179,328,145,328,-1,-314,150,121,150,-56,548,-166,121,-166,-126]
theorem row1459_agrees : matchesRow row1459 key1459 = true := by decide +kernel
def key1460 : Flags.Key := .square 2 0 1000 [269,-207,140,-207,-141,158,-34,140,-34,-48,-754,23,130,23,-120,282,167,130,167,6]
theorem row1460_agrees : matchesRow row1460 key1460 = true := by decide +kernel
def key1461 : Flags.Key := .square 2 1 1000 [-203,-62,34,-62,206,167,7,34,7,699,-209,346,16,346,63,67,-23,16,-23,-312]
theorem row1461_agrees : matchesRow row1461 key1461 = true := by decide +kernel
def key1462 : Flags.Key := .hereditary (.pattern 4 31 16115) 10
theorem row1462_agrees : matchesRow row1462 key1462 = true := by decide +kernel
def key1463 : Flags.Key := .split (.pattern 4 63 32768) 18 false true true
theorem row1463_agrees : matchesRow row1463 key1463 = true := by decide +kernel
def key1464 : Flags.Key := .square 2 1 1000 [-443,-42,230,-42,418,-13,210,230,210,-152,-175,270,195,270,-47,210,-124,195,-124,-280]
theorem row1464_agrees : matchesRow row1464 key1464 = true := by decide +kernel
def key1465 : Flags.Key := .square 4 12 1000 [235,204,204,-157,204,-157,-554,106,204,-554,-157,106,-157,106,106,-144]
theorem row1465_agrees : matchesRow row1465 key1465 = true := by decide +kernel
def key1466 : Flags.Key := .square 4 1 1000 [-145,120,120,143,551,-138,-138,-150,551,-138,-138,-150,-351,118,118,223]
theorem row1466_agrees : matchesRow row1466 key1466 = true := by decide +kernel
def key1467 : Flags.Key := .hereditary (.pattern 4 31 28959) 6
theorem row1467_agrees : matchesRow row1467 key1467 = true := by decide +kernel
def key1468 : Flags.Key := .hereditary (.pattern 4 7 10623) 10
theorem row1468_agrees : matchesRow row1468 key1468 = true := by decide +kernel
def key1469 : Flags.Key := .square 2 1 1000 [141,191,-276,191,-231,-572,36,-276,36,-344,-103,-40,-144,-40,3,-111,-171,-144,-171,357]
theorem row1469_agrees : matchesRow row1469 key1469 = true := by decide +kernel
def key1470 : Flags.Key := .hereditary (.pattern 4 12 60831) 10
theorem row1470_agrees : matchesRow row1470 key1470 = true := by decide +kernel
def key1471 : Flags.Key := .hereditary (.pattern 4 13 24191) 12
theorem row1471_agrees : matchesRow row1471 key1471 = true := by decide +kernel
end Reed.Bitmap
