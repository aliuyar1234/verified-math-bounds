import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1472 : Flags.Key := .square 0 0 1000 [-412,728,-473,-277]
theorem row1472_agrees : matchesRow row1472 key1472 = true := by decide +kernel
def key1473 : Flags.Key := .hereditary (.pattern 4 31 8185) 10
theorem row1473_agrees : matchesRow row1473 key1473 = true := by decide +kernel
def key1474 : Flags.Key := .hereditary (.pattern 4 12 63487) 14
theorem row1474_agrees : matchesRow row1474 key1474 = true := by decide +kernel
def key1475 : Flags.Key := .hereditary (.pattern 4 7 38511) 10
theorem row1475_agrees : matchesRow row1475 key1475 = true := by decide +kernel
def key1476 : Flags.Key := .hereditary (.pattern 4 11 26527) 12
theorem row1476_agrees : matchesRow row1476 key1476 = true := by decide +kernel
def key1477 : Flags.Key := .hereditary (.pattern 4 13 62267) 10
theorem row1477_agrees : matchesRow row1477 key1477 = true := by decide +kernel
def key1478 : Flags.Key := .hereditary (.pattern 4 15 55101) 10
theorem row1478_agrees : matchesRow row1478 key1478 = true := by decide +kernel
def key1479 : Flags.Key := .split (.pattern 4 31 60072) 50 false true true
theorem row1479_agrees : matchesRow row1479 key1479 = true := by decide +kernel
def key1480 : Flags.Key := .hereditary (.pattern 4 3 36655) 10
theorem row1480_agrees : matchesRow row1480 key1480 = true := by decide +kernel
def key1481 : Flags.Key := .hereditary (.pattern 4 1 30587) 12
theorem row1481_agrees : matchesRow row1481 key1481 = true := by decide +kernel
def key1482 : Flags.Key := .hereditary (.pattern 4 31 28955) 6
theorem row1482_agrees : matchesRow row1482 key1482 = true := by decide +kernel
def key1483 : Flags.Key := .square 2 0 1000 [0,-26,-283,26,0,0,-617,283,617,0,0,187,61,-187,0,0,-2,-61,2,0]
theorem row1483_agrees : matchesRow row1483 key1483 = true := by decide +kernel
def key1484 : Flags.Key := .square 4 3 1000 [406,169,-90,-384,-90,-384,-491,-82,135,-192,14,-105,14,-105,-375,175]
theorem row1484_agrees : matchesRow row1484 key1484 = true := by decide +kernel
def key1485 : Flags.Key := .square 4 3 1000 [-323,119,-122,199,-122,199,650,90,-516,121,-107,92,-107,92,125,72]
theorem row1485_agrees : matchesRow row1485 key1485 = true := by decide +kernel
def key1486 : Flags.Key := .square 4 30 1000 [0,345,345,-465,-345,0,0,-151,-345,0,0,-151,465,151,151,0]
theorem row1486_agrees : matchesRow row1486 key1486 = true := by decide +kernel
def key1487 : Flags.Key := .hereditary (.pattern 4 12 40959) 14
theorem row1487_agrees : matchesRow row1487 key1487 = true := by decide +kernel
def key1488 : Flags.Key := .hereditary (.pattern 4 63 27031) 8
theorem row1488_agrees : matchesRow row1488 key1488 = true := by decide +kernel
def key1489 : Flags.Key := .hereditary (.pattern 4 3 43927) 10
theorem row1489_agrees : matchesRow row1489 key1489 = true := by decide +kernel
def key1490 : Flags.Key := .square 2 1 1000 [-319,-41,158,-41,405,-25,-13,158,-13,138,-283,344,-149,344,-196,276,-20,-149,-20,-429]
theorem row1490_agrees : matchesRow row1490 key1490 = true := by decide +kernel
def key1491 : Flags.Key := .square 2 1 1000 [0,327,-139,-327,0,0,178,139,-178,0,0,309,-461,-309,0,0,-185,461,185,0]
theorem row1491_agrees : matchesRow row1491 key1491 = true := by decide +kernel
def key1492 : Flags.Key := .square 4 15 1000 [-261,-372,-244,-130,-244,-130,-52,750,68,-49,104,20,104,20,-186,108]
theorem row1492_agrees : matchesRow row1492 key1492 = true := by decide +kernel
def key1493 : Flags.Key := .hereditary (.pattern 4 31 10111) 8
theorem row1493_agrees : matchesRow row1493 key1493 = true := by decide +kernel
def key1494 : Flags.Key := .square 2 1 1000 [-341,20,13,20,295,-233,86,13,86,280,-458,239,70,239,242,362,-95,70,-95,-326]
theorem row1494_agrees : matchesRow row1494 key1494 = true := by decide +kernel
def key1495 : Flags.Key := .hereditary (.pattern 4 15 54907) 10
theorem row1495_agrees : matchesRow row1495 key1495 = true := by decide +kernel
def key1496 : Flags.Key := .square 2 1 1000 [456,54,-172,54,-397,-75,-194,-172,-194,-113,-293,-30,-88,-30,-17,-522,95,-88,95,286]
theorem row1496_agrees : matchesRow row1496 key1496 = true := by decide +kernel
def key1497 : Flags.Key := .hereditary (.pattern 4 13 63099) 12
theorem row1497_agrees : matchesRow row1497 key1497 = true := by decide +kernel
def key1498 : Flags.Key := .square 2 1 1000 [0,85,213,-85,0,0,196,-213,-196,0,0,444,-459,-444,0,0,27,459,-27,0]
theorem row1498_agrees : matchesRow row1498 key1498 = true := by decide +kernel
def key1499 : Flags.Key := .square 2 1 1000 [403,41,-46,41,-386,-96,-243,-46,-243,179,79,-282,-162,-282,332,-328,137,-162,137,218]
theorem row1499_agrees : matchesRow row1499 key1499 = true := by decide +kernel
def key1500 : Flags.Key := .hereditary (.pattern 4 13 13179) 10
theorem row1500_agrees : matchesRow row1500 key1500 = true := by decide +kernel
def key1501 : Flags.Key := .hereditary (.pattern 4 12 24447) 12
theorem row1501_agrees : matchesRow row1501 key1501 = true := by decide +kernel
def key1502 : Flags.Key := .hereditary (.pattern 4 31 62743) 10
theorem row1502_agrees : matchesRow row1502 key1502 = true := by decide +kernel
def key1503 : Flags.Key := .hereditary (.pattern 4 31 16383) 12
theorem row1503_agrees : matchesRow row1503 key1503 = true := by decide +kernel
def key1504 : Flags.Key := .hereditary (.pattern 4 15 26975) 8
theorem row1504_agrees : matchesRow row1504 key1504 = true := by decide +kernel
def key1505 : Flags.Key := .square 2 1 1000 [-306,-151,249,-151,326,307,134,249,134,109,-45,99,-74,99,152,422,191,-74,191,-427]
theorem row1505_agrees : matchesRow row1505 key1505 = true := by decide +kernel
def key1506 : Flags.Key := .hereditary (.pattern 4 11 35699) 8
theorem row1506_agrees : matchesRow row1506 key1506 = true := by decide +kernel
def key1507 : Flags.Key := .hereditary (.pattern 4 15 33663) 10
theorem row1507_agrees : matchesRow row1507 key1507 = true := by decide +kernel
def key1508 : Flags.Key := .square 0 0 1000 [-425,725,-303,-449]
theorem row1508_agrees : matchesRow row1508 key1508 = true := by decide +kernel
def key1509 : Flags.Key := .hereditary (.pattern 4 3 15167) 10
theorem row1509_agrees : matchesRow row1509 key1509 = true := by decide +kernel
def key1510 : Flags.Key := .hereditary (.pattern 4 15 32113) 8
theorem row1510_agrees : matchesRow row1510 key1510 = true := by decide +kernel
def key1511 : Flags.Key := .hereditary (.pattern 4 1 63357) 12
theorem row1511_agrees : matchesRow row1511 key1511 = true := by decide +kernel
def key1512 : Flags.Key := .square 2 0 1000 [-195,137,-124,137,231,-3,-157,-124,-157,-310,547,-17,-45,-17,332,-287,-308,-45,-308,96]
theorem row1512_agrees : matchesRow row1512 key1512 = true := by decide +kernel
def key1513 : Flags.Key := .square 2 1 1000 [80,93,-95,93,-166,-363,278,-95,278,-510,-292,-41,-54,-41,328,-83,-241,-54,-241,245]
theorem row1513_agrees : matchesRow row1513 key1513 = true := by decide +kernel
def key1514 : Flags.Key := .hereditary (.pattern 4 13 23877) 8
theorem row1514_agrees : matchesRow row1514 key1514 = true := by decide +kernel
def key1515 : Flags.Key := .hereditary (.pattern 4 13 24397) 10
theorem row1515_agrees : matchesRow row1515 key1515 = true := by decide +kernel
def key1516 : Flags.Key := .square 4 12 1000 [-137,-335,-335,88,-335,88,497,-36,-335,497,88,-36,88,-36,-36,29]
theorem row1516_agrees : matchesRow row1516 key1516 = true := by decide +kernel
def key1517 : Flags.Key := .hereditary (.pattern 4 7 10603) 8
theorem row1517_agrees : matchesRow row1517 key1517 = true := by decide +kernel
def key1518 : Flags.Key := .square 2 1 1000 [235,-98,4,-98,-114,430,-256,4,-256,466,144,7,69,7,-189,-368,280,69,280,-146]
theorem row1518_agrees : matchesRow row1518 key1518 = true := by decide +kernel
def key1519 : Flags.Key := .hereditary (.pattern 4 15 3007) 10
theorem row1519_agrees : matchesRow row1519 key1519 = true := by decide +kernel
def key1520 : Flags.Key := .hereditary (.pattern 4 7 5823) 10
theorem row1520_agrees : matchesRow row1520 key1520 = true := by decide +kernel
def key1521 : Flags.Key := .hereditary (.pattern 4 63 15831) 8
theorem row1521_agrees : matchesRow row1521 key1521 = true := by decide +kernel
def key1522 : Flags.Key := .hereditary (.pattern 4 31 19391) 10
theorem row1522_agrees : matchesRow row1522 key1522 = true := by decide +kernel
def key1523 : Flags.Key := .hereditary (.pattern 4 11 44147) 8
theorem row1523_agrees : matchesRow row1523 key1523 = true := by decide +kernel
def key1524 : Flags.Key := .hereditary (.pattern 4 31 22909) 8
theorem row1524_agrees : matchesRow row1524 key1524 = true := by decide +kernel
def key1525 : Flags.Key := .hereditary (.pattern 4 15 15819) 10
theorem row1525_agrees : matchesRow row1525 key1525 = true := by decide +kernel
def key1526 : Flags.Key := .hereditary (.pattern 4 7 29905) 8
theorem row1526_agrees : matchesRow row1526 key1526 = true := by decide +kernel
def key1527 : Flags.Key := .hereditary (.pattern 4 31 16103) 10
theorem row1527_agrees : matchesRow row1527 key1527 = true := by decide +kernel
def key1528 : Flags.Key := .hereditary (.pattern 4 12 32717) 12
theorem row1528_agrees : matchesRow row1528 key1528 = true := by decide +kernel
def key1529 : Flags.Key := .hereditary (.pattern 4 15 15815) 10
theorem row1529_agrees : matchesRow row1529 key1529 = true := by decide +kernel
def key1530 : Flags.Key := .hereditary (.pattern 4 63 16363) 8
theorem row1530_agrees : matchesRow row1530 key1530 = true := by decide +kernel
def key1531 : Flags.Key := .hereditary (.pattern 4 31 14739) 8
theorem row1531_agrees : matchesRow row1531 key1531 = true := by decide +kernel
def key1532 : Flags.Key := .hereditary (.pattern 4 3 28287) 12
theorem row1532_agrees : matchesRow row1532 key1532 = true := by decide +kernel
def key1533 : Flags.Key := .square 4 30 1000 [0,-3,-3,703,3,0,0,-52,3,0,0,-52,-703,52,52,0]
theorem row1533_agrees : matchesRow row1533 key1533 = true := by decide +kernel
def key1534 : Flags.Key := .square 2 1 1000 [0,141,55,-141,0,0,378,-55,-378,0,0,356,-427,-356,0,0,160,427,-160,0]
theorem row1534_agrees : matchesRow row1534 key1534 = true := by decide +kernel
def key1535 : Flags.Key := .square 4 3 1000 [-150,-280,-166,88,-166,88,681,92,-240,368,-218,64,-218,64,244,19]
theorem row1535_agrees : matchesRow row1535 key1535 = true := by decide +kernel
end Reed.Bitmap
