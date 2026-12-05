import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1536 : Flags.Key := .square 4 13 1000 [-299,335,335,-91,114,-237,461,209,114,461,-237,209,-63,-72,-72,108]
theorem row1536_agrees : matchesRow row1536 key1536 = true := by decide +kernel
def key1537 : Flags.Key := .square 4 3 1000 [-403,175,39,464,39,464,100,189,351,30,15,-217,15,-217,294,149]
theorem row1537_agrees : matchesRow row1537 key1537 = true := by decide +kernel
def key1538 : Flags.Key := .square 2 1 1000 [-92,-111,-43,-111,97,344,112,-43,112,486,465,-7,102,-7,-420,247,178,102,178,-190]
theorem row1538_agrees : matchesRow row1538 key1538 = true := by decide +kernel
def key1539 : Flags.Key := .square 2 1 1000 [466,2,-69,2,-428,-305,-96,-69,-96,164,306,-239,1,-239,-197,-234,207,1,207,256]
theorem row1539_agrees : matchesRow row1539 key1539 = true := by decide +kernel
def key1540 : Flags.Key := .hereditary (.pattern 4 15 38911) 14
theorem row1540_agrees : matchesRow row1540 key1540 = true := by decide +kernel
def key1541 : Flags.Key := .square 4 1 1000 [0,-228,228,0,0,412,-412,0,0,412,-412,0,0,-330,330,0]
theorem row1541_agrees : matchesRow row1541 key1541 = true := by decide +kernel
def key1542 : Flags.Key := .square 2 1 1000 [0,-413,227,413,0,0,-401,-227,401,0,0,68,302,-68,0,0,146,-302,-146,0]
theorem row1542_agrees : matchesRow row1542 key1542 = true := by decide +kernel
def key1543 : Flags.Key := .square 2 0 1000 [-54,8,112,8,110,-133,323,112,323,530,154,-14,36,-14,-397,97,-358,36,-358,-40]
theorem row1543_agrees : matchesRow row1543 key1543 = true := by decide +kernel
def key1544 : Flags.Key := .square 2 1 1000 [-341,2,-183,2,292,-25,197,-183,197,-391,-145,84,51,84,29,622,-179,51,-179,-87]
theorem row1544_agrees : matchesRow row1544 key1544 = true := by decide +kernel
def key1545 : Flags.Key := .square 4 15 1000 [-168,549,163,172,163,172,311,-481,393,-144,-4,107,-4,107,143,102]
theorem row1545_agrees : matchesRow row1545 key1545 = true := by decide +kernel
def key1546 : Flags.Key := .square 2 1 1000 [-385,-90,-2,-90,389,211,-125,-2,-125,274,65,222,214,222,-32,503,28,214,28,-289]
theorem row1546_agrees : matchesRow row1546 key1546 = true := by decide +kernel
def key1547 : Flags.Key := .square 2 1 1000 [0,367,-267,-367,0,0,318,267,-318,0,0,286,-332,-286,0,0,2,332,-2,0]
theorem row1547_agrees : matchesRow row1547 key1547 = true := by decide +kernel
def key1548 : Flags.Key := .square 2 1 1000 [-335,-83,322,-83,409,-93,101,322,101,236,-43,209,10,209,-252,273,1,10,1,-433]
theorem row1548_agrees : matchesRow row1548 key1548 = true := by decide +kernel
def key1549 : Flags.Key := .square 2 1 1000 [-340,-111,13,-111,392,279,96,13,96,-29,101,381,162,381,-211,293,-114,162,-114,-316]
theorem row1549_agrees : matchesRow row1549 key1549 = true := by decide +kernel
def key1550 : Flags.Key := .square 2 1 1000 [0,-262,-104,262,0,0,-281,104,281,0,0,-354,351,354,0,0,305,-351,-305,0]
theorem row1550_agrees : matchesRow row1550 key1550 = true := by decide +kernel
def key1551 : Flags.Key := .hereditary (.pattern 4 15 11735) 10
theorem row1551_agrees : matchesRow row1551 key1551 = true := by decide +kernel
def key1552 : Flags.Key := .square 2 1 1000 [359,-75,33,-75,-280,345,-193,33,-193,-69,68,-376,97,-376,355,-252,195,97,195,95]
theorem row1552_agrees : matchesRow row1552 key1552 = true := by decide +kernel
def key1553 : Flags.Key := .square 2 1 1000 [245,138,-225,138,-268,-230,-38,-225,-38,-204,249,-29,-41,-29,-407,-480,-101,-41,-101,385]
theorem row1553_agrees : matchesRow row1553 key1553 = true := by decide +kernel
def key1554 : Flags.Key := .square 2 0 1000 [119,-96,116,-96,15,318,265,116,265,-380,-326,3,68,3,-147,147,-391,68,-391,299]
theorem row1554_agrees : matchesRow row1554 key1554 = true := by decide +kernel
def key1555 : Flags.Key := .hereditary (.pattern 4 30 11471) 8
theorem row1555_agrees : matchesRow row1555 key1555 = true := by decide +kernel
def key1556 : Flags.Key := .hereditary (.pattern 4 31 30599) 8
theorem row1556_agrees : matchesRow row1556 key1556 = true := by decide +kernel
def key1557 : Flags.Key := .square 2 0 1000 [-242,163,-156,163,90,-193,69,-156,69,160,672,-5,-66,-5,83,-510,72,-66,72,-144]
theorem row1557_agrees : matchesRow row1557 key1557 = true := by decide +kernel
def key1558 : Flags.Key := .hereditary (.pattern 4 3 60055) 10
theorem row1558_agrees : matchesRow row1558 key1558 = true := by decide +kernel
def key1559 : Flags.Key := .hereditary (.pattern 4 1 64895) 14
theorem row1559_agrees : matchesRow row1559 key1559 = true := by decide +kernel
def key1560 : Flags.Key := .hereditary (.pattern 4 13 2943) 10
theorem row1560_agrees : matchesRow row1560 key1560 = true := by decide +kernel
def key1561 : Flags.Key := .hereditary (.pattern 4 12 34959) 6
theorem row1561_agrees : matchesRow row1561 key1561 = true := by decide +kernel
def key1562 : Flags.Key := .square 0 0 1000 [-458,738,-295,-398]
theorem row1562_agrees : matchesRow row1562 key1562 = true := by decide +kernel
def key1563 : Flags.Key := .hereditary (.pattern 4 13 8959) 10
theorem row1563_agrees : matchesRow row1563 key1563 = true := by decide +kernel
def key1564 : Flags.Key := .hereditary (.pattern 4 3 3887) 10
theorem row1564_agrees : matchesRow row1564 key1564 = true := by decide +kernel
def key1565 : Flags.Key := .hereditary (.pattern 4 13 45947) 10
theorem row1565_agrees : matchesRow row1565 key1565 = true := by decide +kernel
def key1566 : Flags.Key := .hereditary (.pattern 4 15 16379) 12
theorem row1566_agrees : matchesRow row1566 key1566 = true := by decide +kernel
def key1567 : Flags.Key := .square 2 1 100 [0,-6,69,6,0,0,2,-69,-2,0,0,-12,2,12,0,0,1,-2,-1,0]
theorem row1567_agrees : matchesRow row1567 key1567 = true := by decide +kernel
def key1568 : Flags.Key := .hereditary (.pattern 4 0 65535) 16
theorem row1568_agrees : matchesRow row1568 key1568 = true := by decide +kernel
def key1569 : Flags.Key := .square 4 30 1000 [0,145,145,621,-145,0,0,-189,-145,0,0,-189,-621,189,189,0]
theorem row1569_agrees : matchesRow row1569 key1569 = true := by decide +kernel
def key1570 : Flags.Key := .square 2 1 1000 [0,-286,168,286,0,0,-410,-168,410,0,0,-400,248,400,0,0,17,-248,-17,0]
theorem row1570_agrees : matchesRow row1570 key1570 = true := by decide +kernel
def key1571 : Flags.Key := .square 2 1 1000 [0,133,42,-133,0,0,56,-42,-56,0,0,512,-464,-512,0,0,-17,464,17,0]
theorem row1571_agrees : matchesRow row1571 key1571 = true := by decide +kernel
def key1572 : Flags.Key := .square 4 3 1000 [-366,-133,-83,406,-83,406,551,80,-83,235,120,-226,120,-226,-15,-17]
theorem row1572_agrees : matchesRow row1572 key1572 = true := by decide +kernel
def key1573 : Flags.Key := .square 4 3 1000 [221,129,233,-191,233,-191,-617,-99,187,-159,100,-62,100,-62,-440,283]
theorem row1573_agrees : matchesRow row1573 key1573 = true := by decide +kernel
def key1574 : Flags.Key := .square 4 15 1000 [201,-440,-281,-92,-281,-92,18,350,-430,330,-219,-26,-219,-26,-217,-172]
theorem row1574_agrees : matchesRow row1574 key1574 = true := by decide +kernel
def key1575 : Flags.Key := .square 2 1 1000 [-334,-77,11,-77,446,60,-5,11,-5,-240,-339,236,252,236,5,336,-104,252,-104,-359]
theorem row1575_agrees : matchesRow row1575 key1575 = true := by decide +kernel
def key1576 : Flags.Key := .square 4 12 1000 [-282,-173,-173,66,-173,66,588,133,-173,588,66,133,66,133,133,-144]
theorem row1576_agrees : matchesRow row1576 key1576 = true := by decide +kernel
def key1577 : Flags.Key := .square 2 1 1000 [-282,-138,50,-138,268,69,324,50,324,-139,51,75,18,75,-108,703,-33,18,-33,-223]
theorem row1577_agrees : matchesRow row1577 key1577 = true := by decide +kernel
def key1578 : Flags.Key := .square 2 1 1000 [-410,-18,110,-18,354,-26,103,110,103,-47,-311,238,40,238,436,319,-232,40,-232,-212]
theorem row1578_agrees : matchesRow row1578 key1578 = true := by decide +kernel
def key1579 : Flags.Key := .square 2 1 1000 [0,-358,-198,358,0,0,-277,198,277,0,0,-223,398,223,0,0,219,-398,-219,0]
theorem row1579_agrees : matchesRow row1579 key1579 = true := by decide +kernel
def key1580 : Flags.Key := .square 2 1 1000 [-69,-185,1,-185,110,391,131,1,131,597,-29,101,115,101,-275,445,63,115,63,-205]
theorem row1580_agrees : matchesRow row1580 key1580 = true := by decide +kernel
def key1581 : Flags.Key := .hereditary (.pattern 4 31 29055) 8
theorem row1581_agrees : matchesRow row1581 key1581 = true := by decide +kernel
def key1582 : Flags.Key := .square 2 1 1000 [-290,-174,255,-174,422,278,51,255,51,-67,90,190,-50,190,-85,390,20,-50,20,-464]
theorem row1582_agrees : matchesRow row1582 key1582 = true := by decide +kernel
def key1583 : Flags.Key := .square 2 0 1000 [202,-99,125,-99,-87,-28,88,125,88,-356,-539,-65,1,-65,-78,634,-120,1,-120,151]
theorem row1583_agrees : matchesRow row1583 key1583 = true := by decide +kernel
def key1584 : Flags.Key := .square 2 0 1000 [-215,105,49,105,56,-324,113,49,113,509,581,-20,-16,-20,73,-391,42,-16,42,-179]
theorem row1584_agrees : matchesRow row1584 key1584 = true := by decide +kernel
def key1585 : Flags.Key := .square 2 0 1000 [149,-50,51,-50,17,275,139,51,139,-358,-403,-94,4,-94,1,318,-460,4,-460,144]
theorem row1585_agrees : matchesRow row1585 key1585 = true := by decide +kernel
def key1586 : Flags.Key := .hereditary (.pattern 4 13 34655) 10
theorem row1586_agrees : matchesRow row1586 key1586 = true := by decide +kernel
def key1587 : Flags.Key := .square 0 0 1000 [-483,756,-328,-298]
theorem row1587_agrees : matchesRow row1587 key1587 = true := by decide +kernel
def key1588 : Flags.Key := .square 2 1 1000 [-269,-109,64,-109,341,24,-58,64,-58,438,71,128,69,128,-80,530,122,69,122,-465]
theorem row1588_agrees : matchesRow row1588 key1588 = true := by decide +kernel
def key1589 : Flags.Key := .hereditary (.pattern 4 30 3823) 10
theorem row1589_agrees : matchesRow row1589 key1589 = true := by decide +kernel
def key1590 : Flags.Key := .square 2 0 1000 [-250,103,236,103,209,85,-292,236,-292,-136,666,-62,4,-62,242,-101,-140,4,-140,-76]
theorem row1590_agrees : matchesRow row1590 key1590 = true := by decide +kernel
def key1591 : Flags.Key := .split (.pattern 4 63 59528) 50 false true true
theorem row1591_agrees : matchesRow row1591 key1591 = true := by decide +kernel
def key1592 : Flags.Key := .hereditary (.pattern 4 15 24485) 10
theorem row1592_agrees : matchesRow row1592 key1592 = true := by decide +kernel
def key1593 : Flags.Key := .square 2 1 1000 [-343,27,91,27,269,-361,259,91,259,-282,-235,292,54,292,-189,277,-229,54,-229,-1]
theorem row1593_agrees : matchesRow row1593 key1593 = true := by decide +kernel
def key1594 : Flags.Key := .split (.pattern 4 31 43144) 35 false true true
theorem row1594_agrees : matchesRow row1594 key1594 = true := by decide +kernel
def key1595 : Flags.Key := .hereditary (.pattern 4 15 38839) 12
theorem row1595_agrees : matchesRow row1595 key1595 = true := by decide +kernel
def key1596 : Flags.Key := .hereditary (.pattern 4 3 34623) 10
theorem row1596_agrees : matchesRow row1596 key1596 = true := by decide +kernel
def key1597 : Flags.Key := .hereditary (.pattern 4 13 29587) 8
theorem row1597_agrees : matchesRow row1597 key1597 = true := by decide +kernel
def key1598 : Flags.Key := .hereditary (.pattern 4 13 30719) 14
theorem row1598_agrees : matchesRow row1598 key1598 = true := by decide +kernel
def key1599 : Flags.Key := .hereditary (.pattern 4 3 64663) 10
theorem row1599_agrees : matchesRow row1599 key1599 = true := by decide +kernel
end Reed.Bitmap
