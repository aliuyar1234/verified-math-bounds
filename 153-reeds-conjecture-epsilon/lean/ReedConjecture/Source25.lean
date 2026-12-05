import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1600 : Flags.Key := .hereditary (.pattern 4 31 29535) 8
theorem row1600_agrees : matchesRow row1600 key1600 = true := by decide +kernel
def key1601 : Flags.Key := .hereditary (.pattern 4 13 59247) 12
theorem row1601_agrees : matchesRow row1601 key1601 = true := by decide +kernel
def key1602 : Flags.Key := .square 4 7 1000 [-17,76,-164,8,-164,8,413,17,-164,8,413,17,413,17,-622,111]
theorem row1602_agrees : matchesRow row1602 key1602 = true := by decide +kernel
def key1603 : Flags.Key := .square 4 30 1000 [0,-97,-97,693,97,0,0,26,97,0,0,26,-693,-26,-26,0]
theorem row1603_agrees : matchesRow row1603 key1603 = true := by decide +kernel
def key1604 : Flags.Key := .square 2 1 1000 [0,-272,82,272,0,0,-284,-82,284,0,0,-426,393,426,0,0,-44,-393,44,0]
theorem row1604_agrees : matchesRow row1604 key1604 = true := by decide +kernel
def key1605 : Flags.Key := .square 4 3 1000 [-276,-59,-207,360,-207,360,720,-51,105,1,-111,-34,-111,-34,120,41]
theorem row1605_agrees : matchesRow row1605 key1605 = true := by decide +kernel
def key1606 : Flags.Key := .square 2 0 1000 [0,93,-681,-93,0,0,-19,681,19,0,0,139,-75,-139,0,0,-44,75,44,0]
theorem row1606_agrees : matchesRow row1606 key1606 = true := by decide +kernel
def key1607 : Flags.Key := .square 4 15 1000 [239,572,1,-190,1,-190,267,-450,-125,-203,100,-22,100,-22,81,-431]
theorem row1607_agrees : matchesRow row1607 key1607 = true := by decide +kernel
def key1608 : Flags.Key := .square 2 1 1000 [463,62,36,62,-425,-256,-170,36,-170,-111,25,-251,-60,-251,-87,-349,-8,-60,-8,443]
theorem row1608_agrees : matchesRow row1608 key1608 = true := by decide +kernel
def key1609 : Flags.Key := .square 2 0 1000 [0,67,72,-67,0,0,633,-72,-633,0,0,-114,-136,114,0,0,-240,136,240,0]
theorem row1609_agrees : matchesRow row1609 key1609 = true := by decide +kernel
def key1610 : Flags.Key := .square 2 1 1000 [0,-385,-54,385,0,0,-244,54,244,0,0,-110,480,110,0,0,217,-480,-217,0]
theorem row1610_agrees : matchesRow row1610 key1610 = true := by decide +kernel
def key1611 : Flags.Key := .square 2 1 1000 [418,50,-82,50,-403,-142,-130,-82,-130,305,11,-313,131,-313,31,-410,170,131,170,202]
theorem row1611_agrees : matchesRow row1611 key1611 = true := by decide +kernel
def key1612 : Flags.Key := .hereditary (.pattern 4 31 11231) 10
theorem row1612_agrees : matchesRow row1612 key1612 = true := by decide +kernel
def key1613 : Flags.Key := .hereditary (.pattern 4 31 30045) 8
theorem row1613_agrees : matchesRow row1613 key1613 = true := by decide +kernel
def key1614 : Flags.Key := .hereditary (.pattern 4 7 10647) 8
theorem row1614_agrees : matchesRow row1614 key1614 = true := by decide +kernel
def key1615 : Flags.Key := .hereditary (.pattern 4 31 14591) 10
theorem row1615_agrees : matchesRow row1615 key1615 = true := by decide +kernel
def key1616 : Flags.Key := .square 4 12 1000 [31,-360,-360,-11,-360,-11,483,-54,-360,483,-11,-54,-11,-54,-54,-35]
theorem row1616_agrees : matchesRow row1616 key1616 = true := by decide +kernel
def key1617 : Flags.Key := .square 2 0 1000 [277,-133,35,-133,-146,177,-17,35,-17,-130,-727,-50,34,-50,-130,416,-36,34,-36,295]
theorem row1617_agrees : matchesRow row1617 key1617 = true := by decide +kernel
def key1618 : Flags.Key := .square 2 1 1000 [313,83,-195,83,-404,-346,-99,-195,-99,-323,112,-243,-8,-243,122,-65,108,-8,108,481]
theorem row1618_agrees : matchesRow row1618 key1618 = true := by decide +kernel
def key1619 : Flags.Key := .square 2 1 1000 [0,138,366,-138,0,0,81,-366,-81,0,0,398,-425,-398,0,0,-40,425,40,0]
theorem row1619_agrees : matchesRow row1619 key1619 = true := by decide +kernel
def key1620 : Flags.Key := .square 2 1 1000 [-453,-35,151,-35,379,-137,165,151,165,49,-255,278,93,278,188,390,-169,93,-169,-215]
theorem row1620_agrees : matchesRow row1620 key1620 = true := by decide +kernel
def key1621 : Flags.Key := .hereditary (.pattern 4 1 30655) 14
theorem row1621_agrees : matchesRow row1621 key1621 = true := by decide +kernel
def key1622 : Flags.Key := .square 2 0 1000 [-120,71,218,71,23,49,-477,218,-477,-175,311,-87,-69,-87,472,32,146,-69,146,-58]
theorem row1622_agrees : matchesRow row1622 key1622 = true := by decide +kernel
def key1623 : Flags.Key := .hereditary (.pattern 4 3 62331) 12
theorem row1623_agrees : matchesRow row1623 key1623 = true := by decide +kernel
def key1624 : Flags.Key := .square 2 1 1000 [-252,-140,33,-140,289,130,278,33,278,63,-124,9,-4,9,-91,723,-1,-4,-1,-301]
theorem row1624_agrees : matchesRow row1624 key1624 = true := by decide +kernel
def key1625 : Flags.Key := .hereditary (.pattern 4 11 65131) 8
theorem row1625_agrees : matchesRow row1625 key1625 = true := by decide +kernel
def key1626 : Flags.Key := .hereditary (.pattern 4 31 27127) 10
theorem row1626_agrees : matchesRow row1626 key1626 = true := by decide +kernel
def key1627 : Flags.Key := .split (.pattern 4 63 60032) 50 false true true
theorem row1627_agrees : matchesRow row1627 key1627 = true := by decide +kernel
def key1628 : Flags.Key := .square 2 0 1000 [90,-69,190,-69,34,53,365,190,365,-47,-235,-48,39,-48,-418,358,-356,39,-356,134]
theorem row1628_agrees : matchesRow row1628 key1628 = true := by decide +kernel
def key1629 : Flags.Key := .hereditary (.pattern 4 3 16279) 10
theorem row1629_agrees : matchesRow row1629 key1629 = true := by decide +kernel
def key1630 : Flags.Key := .hereditary (.pattern 4 1 59359) 14
theorem row1630_agrees : matchesRow row1630 key1630 = true := by decide +kernel
def key1631 : Flags.Key := .hereditary (.pattern 4 15 24235) 10
theorem row1631_agrees : matchesRow row1631 key1631 = true := by decide +kernel
def key1632 : Flags.Key := .split (.pattern 4 31 59528) 50 false true true
theorem row1632_agrees : matchesRow row1632 key1632 = true := by decide +kernel
def key1633 : Flags.Key := .hereditary (.pattern 4 13 639) 8
theorem row1633_agrees : matchesRow row1633 key1633 = true := by decide +kernel
def key1634 : Flags.Key := .hereditary (.pattern 4 12 4057) 10
theorem row1634_agrees : matchesRow row1634 key1634 = true := by decide +kernel
def key1635 : Flags.Key := .hereditary (.pattern 4 3 51071) 12
theorem row1635_agrees : matchesRow row1635 key1635 = true := by decide +kernel
def key1636 : Flags.Key := .hereditary (.pattern 4 12 59535) 8
theorem row1636_agrees : matchesRow row1636 key1636 = true := by decide +kernel
def key1637 : Flags.Key := .split (.pattern 4 31 61160) 70 false true true
theorem row1637_agrees : matchesRow row1637 key1637 = true := by decide +kernel
def key1638 : Flags.Key := .hereditary (.pattern 4 31 16107) 10
theorem row1638_agrees : matchesRow row1638 key1638 = true := by decide +kernel
def key1639 : Flags.Key := .hereditary (.pattern 4 12 57215) 14
theorem row1639_agrees : matchesRow row1639 key1639 = true := by decide +kernel
def key1640 : Flags.Key := .hereditary (.pattern 4 15 32701) 12
theorem row1640_agrees : matchesRow row1640 key1640 = true := by decide +kernel
def key1641 : Flags.Key := .hereditary (.pattern 4 13 14051) 10
theorem row1641_agrees : matchesRow row1641 key1641 = true := by decide +kernel
def key1642 : Flags.Key := .hereditary (.pattern 4 7 11487) 10
theorem row1642_agrees : matchesRow row1642 key1642 = true := by decide +kernel
def key1643 : Flags.Key := .hereditary (.pattern 4 7 32255) 14
theorem row1643_agrees : matchesRow row1643 key1643 = true := by decide +kernel
def key1644 : Flags.Key := .hereditary (.pattern 4 7 11471) 8
theorem row1644_agrees : matchesRow row1644 key1644 = true := by decide +kernel
def key1645 : Flags.Key := .square 0 0 1000 [-477,740,-297,-371]
theorem row1645_agrees : matchesRow row1645 key1645 = true := by decide +kernel
def key1646 : Flags.Key := .hereditary (.pattern 4 11 35691) 8
theorem row1646_agrees : matchesRow row1646 key1646 = true := by decide +kernel
def key1647 : Flags.Key := .hereditary (.pattern 4 1 14203) 12
theorem row1647_agrees : matchesRow row1647 key1647 = true := by decide +kernel
def key1648 : Flags.Key := .hereditary (.pattern 4 15 7843) 8
theorem row1648_agrees : matchesRow row1648 key1648 = true := by decide +kernel
def key1649 : Flags.Key := .hereditary (.pattern 4 7 11735) 10
theorem row1649_agrees : matchesRow row1649 key1649 = true := by decide +kernel
def key1650 : Flags.Key := .square 2 1 1000 [0,309,73,-309,0,0,133,-73,-133,0,0,472,-236,-472,0,0,-321,236,321,0]
theorem row1650_agrees : matchesRow row1650 key1650 = true := by decide +kernel
def key1651 : Flags.Key := .hereditary (.pattern 4 3 55103) 12
theorem row1651_agrees : matchesRow row1651 key1651 = true := by decide +kernel
def key1652 : Flags.Key := .square 2 0 1000 [0,-3,618,3,0,0,-198,-618,198,0,0,-231,-100,231,0,0,123,100,-123,0]
theorem row1652_agrees : matchesRow row1652 key1652 = true := by decide +kernel
def key1653 : Flags.Key := .square 2 1 1000 [0,-127,-112,127,0,0,-167,112,167,0,0,-391,535,391,0,0,-65,-535,65,0]
theorem row1653_agrees : matchesRow row1653 key1653 = true := by decide +kernel
def key1654 : Flags.Key := .square 4 15 1000 [-265,-342,-245,151,-245,151,-123,738,136,-197,-29,-1,-29,-1,16,165]
theorem row1654_agrees : matchesRow row1654 key1654 = true := by decide +kernel
def key1655 : Flags.Key := .square 2 1 1000 [0,469,-5,-469,0,0,255,5,-255,0,0,195,-414,-195,0,0,-72,414,72,0]
theorem row1655_agrees : matchesRow row1655 key1655 = true := by decide +kernel
def key1656 : Flags.Key := .square 2 1 1000 [0,-340,-287,340,0,0,224,287,-224,0,0,-84,473,84,0,0,145,-473,-145,0]
theorem row1656_agrees : matchesRow row1656 key1656 = true := by decide +kernel
def key1657 : Flags.Key := .square 4 3 1000 [303,-30,158,-200,158,-200,-650,-158,369,-203,85,-148,85,-148,-302,62]
theorem row1657_agrees : matchesRow row1657 key1657 = true := by decide +kernel
def key1658 : Flags.Key := .hereditary (.pattern 4 31 31439) 10
theorem row1658_agrees : matchesRow row1658 key1658 = true := by decide +kernel
def key1659 : Flags.Key := .square 2 1 1000 [0,-108,2,108,0,0,-567,-2,567,0,0,-131,305,131,0,0,-238,-305,238,0]
theorem row1659_agrees : matchesRow row1659 key1659 = true := by decide +kernel
def key1660 : Flags.Key := .square 4 12 1000 [-260,-271,-271,196,-271,196,354,178,-271,354,196,178,196,178,178,329]
theorem row1660_agrees : matchesRow row1660 key1660 = true := by decide +kernel
def key1661 : Flags.Key := .square 2 1 1000 [-347,-71,171,-71,430,213,49,171,49,72,-74,92,-175,92,22,480,-22,-175,-22,-505]
theorem row1661_agrees : matchesRow row1661 key1661 = true := by decide +kernel
def key1662 : Flags.Key := .hereditary (.pattern 4 15 10603) 6
theorem row1662_agrees : matchesRow row1662 key1662 = true := by decide +kernel
def key1663 : Flags.Key := .square 2 1 1000 [287,190,-70,190,-388,-366,-121,-70,-121,55,-56,-45,-196,-45,6,-523,-8,-196,-8,402]
theorem row1663_agrees : matchesRow row1663 key1663 = true := by decide +kernel
end Reed.Bitmap
