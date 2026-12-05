import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key576 : Flags.Key := .hereditary (.pattern 4 30 36719) 10
theorem row576_agrees : matchesRow row576 key576 = true := by decide +kernel
def key577 : Flags.Key := .square 2 1 100 [0,22,28,-22,0,0,-1,-28,1,0,0,0,-54,0,0,0,-29,54,29,0]
theorem row577_agrees : matchesRow row577 key577 = true := by decide +kernel
def key578 : Flags.Key := .square 0 0 1000 [-450,750,-174,-453]
theorem row578_agrees : matchesRow row578 key578 = true := by decide +kernel
def key579 : Flags.Key := .square 2 0 1000 [0,28,62,-28,0,0,-693,-62,693,0,0,-49,-83,49,0,0,78,83,-78,0]
theorem row579_agrees : matchesRow row579 key579 = true := by decide +kernel
def key580 : Flags.Key := .square 4 3 1000 [363,44,98,-436,98,-436,-470,-123,-10,-262,6,119,6,119,-330,-159]
theorem row580_agrees : matchesRow row580 key580 = true := by decide +kernel
def key581 : Flags.Key := .square 2 1 1000 [-360,-65,69,-65,404,235,190,69,190,-93,-171,243,161,243,288,237,-185,161,-185,-382]
theorem row581_agrees : matchesRow row581 key581 = true := by decide +kernel
def key582 : Flags.Key := .square 4 12 1000 [431,92,92,-15,92,-15,-379,-346,92,-379,-15,-346,-15,-346,-346,-115]
theorem row582_agrees : matchesRow row582 key582 = true := by decide +kernel
def key583 : Flags.Key := .square 4 13 1000 [0,292,-292,0,201,-327,-310,37,-201,310,327,-37,0,-412,412,0]
theorem row583_agrees : matchesRow row583 key583 = true := by decide +kernel
def key584 : Flags.Key := .square 4 3 1000 [-411,546,-49,336,-49,336,235,264,-185,49,196,-124,196,-124,120,134]
theorem row584_agrees : matchesRow row584 key584 = true := by decide +kernel
def key585 : Flags.Key := .split (.pattern 4 63 59624) 50 false true true
theorem row585_agrees : matchesRow row585 key585 = true := by decide +kernel
def key586 : Flags.Key := .hereditary (.pattern 4 31 15327) 10
theorem row586_agrees : matchesRow row586 key586 = true := by decide +kernel
def key587 : Flags.Key := .square 2 1 1000 [0,-366,182,366,0,0,337,-182,-337,0,0,-147,261,147,0,0,360,-261,-360,0]
theorem row587_agrees : matchesRow row587 key587 = true := by decide +kernel
def key588 : Flags.Key := .square 2 1 1000 [-305,-20,28,-20,208,81,51,28,51,-126,-18,640,60,640,-19,-31,-28,60,-28,-54]
theorem row588_agrees : matchesRow row588 key588 = true := by decide +kernel
def key589 : Flags.Key := .square 0 0 1000 [-534,816,-153,-159]
theorem row589_agrees : matchesRow row589 key589 = true := by decide +kernel
def key590 : Flags.Key := .hereditary (.pattern 4 15 32643) 10
theorem row590_agrees : matchesRow row590 key590 = true := by decide +kernel
def key591 : Flags.Key := .square 2 1 1000 [437,-22,-55,-22,-386,86,-284,-55,-284,-13,95,-173,-87,-173,76,-451,267,-87,267,219]
theorem row591_agrees : matchesRow row591 key591 = true := by decide +kernel
def key592 : Flags.Key := .hereditary (.pattern 4 15 7159) 10
theorem row592_agrees : matchesRow row592 key592 = true := by decide +kernel
def key593 : Flags.Key := .hereditary (.pattern 4 13 63359) 14
theorem row593_agrees : matchesRow row593 key593 = true := by decide +kernel
def key594 : Flags.Key := .square 2 1 1000 [259,24,217,24,-274,-340,-30,217,-30,-222,-152,-440,47,-440,207,-190,10,47,10,319]
theorem row594_agrees : matchesRow row594 key594 = true := by decide +kernel
def key595 : Flags.Key := .square 2 1 1000 [0,194,-142,-194,0,0,170,142,-170,0,0,513,-387,-513,0,0,-18,387,18,0]
theorem row595_agrees : matchesRow row595 key595 = true := by decide +kernel
def key596 : Flags.Key := .hereditary (.pattern 4 63 22421) 6
theorem row596_agrees : matchesRow row596 key596 = true := by decide +kernel
def key597 : Flags.Key := .square 2 0 1000 [60,-28,134,-28,113,53,-232,134,-232,-77,-182,-79,3,-79,-92,626,-399,3,-399,256]
theorem row597_agrees : matchesRow row597 key597 = true := by decide +kernel
def key598 : Flags.Key := .hereditary (.pattern 4 30 6385) 6
theorem row598_agrees : matchesRow row598 key598 = true := by decide +kernel
def key599 : Flags.Key := .split (.pattern 4 31 59520) 35 false true true
theorem row599_agrees : matchesRow row599 key599 = true := by decide +kernel
def key600 : Flags.Key := .square 2 1 1000 [-208,-117,31,-117,243,-90,235,31,235,-212,-284,268,191,268,-252,565,-45,191,-45,-142]
theorem row600_agrees : matchesRow row600 key600 = true := by decide +kernel
def key601 : Flags.Key := .hereditary (.pattern 4 15 55167) 12
theorem row601_agrees : matchesRow row601 key601 = true := by decide +kernel
def key602 : Flags.Key := .hereditary (.pattern 4 11 11051) 6
theorem row602_agrees : matchesRow row602 key602 = true := by decide +kernel
def key603 : Flags.Key := .square 2 0 1000 [214,-134,-222,-134,-1,-38,-89,-222,-89,26,-650,116,64,116,-294,496,18,64,18,-110]
theorem row603_agrees : matchesRow row603 key603 = true := by decide +kernel
def key604 : Flags.Key := .hereditary (.pattern 4 13 4787) 6
theorem row604_agrees : matchesRow row604 key604 = true := by decide +kernel
def key605 : Flags.Key := .square 2 1 1000 [-346,52,-136,52,305,-295,71,-136,71,-452,92,288,102,288,-17,413,-187,102,-187,-87]
theorem row605_agrees : matchesRow row605 key605 = true := by decide +kernel
def key606 : Flags.Key := .square 2 0 1000 [125,-52,77,-52,-161,113,278,77,278,-436,-385,-50,-40,-50,62,324,-197,-40,-197,491]
theorem row606_agrees : matchesRow row606 key606 = true := by decide +kernel
def key607 : Flags.Key := .hereditary (.pattern 4 30 3823) 8
theorem row607_agrees : matchesRow row607 key607 = true := by decide +kernel
def key608 : Flags.Key := .hereditary (.pattern 4 15 16267) 10
theorem row608_agrees : matchesRow row608 key608 = true := by decide +kernel
def key609 : Flags.Key := .square 2 1 1000 [-301,-80,-93,-80,357,281,-23,-93,-23,9,-162,133,24,133,112,680,12,24,12,-366]
theorem row609_agrees : matchesRow row609 key609 = true := by decide +kernel
def key610 : Flags.Key := .hereditary (.pattern 4 13 14707) 8
theorem row610_agrees : matchesRow row610 key610 = true := by decide +kernel
def key611 : Flags.Key := .hereditary (.pattern 4 15 50511) 8
theorem row611_agrees : matchesRow row611 key611 = true := by decide +kernel
def key612 : Flags.Key := .hereditary (.pattern 4 63 5887) 6
theorem row612_agrees : matchesRow row612 key612 = true := by decide +kernel
def key613 : Flags.Key := .hereditary (.pattern 4 15 55147) 10
theorem row613_agrees : matchesRow row613 key613 = true := by decide +kernel
def key614 : Flags.Key := .hereditary (.pattern 4 13 5011) 6
theorem row614_agrees : matchesRow row614 key614 = true := by decide +kernel
def key615 : Flags.Key := .hereditary (.pattern 4 13 47479) 10
theorem row615_agrees : matchesRow row615 key615 = true := by decide +kernel
def key616 : Flags.Key := .hereditary (.pattern 4 13 5015) 6
theorem row616_agrees : matchesRow row616 key616 = true := by decide +kernel
def key617 : Flags.Key := .hereditary (.pattern 4 31 13115) 6
theorem row617_agrees : matchesRow row617 key617 = true := by decide +kernel
def key618 : Flags.Key := .hereditary (.pattern 4 3 54653) 10
theorem row618_agrees : matchesRow row618 key618 = true := by decide +kernel
def key619 : Flags.Key := .hereditary (.pattern 4 3 38295) 8
theorem row619_agrees : matchesRow row619 key619 = true := by decide +kernel
def key620 : Flags.Key := .hereditary (.pattern 4 63 14043) 6
theorem row620_agrees : matchesRow row620 key620 = true := by decide +kernel
def key621 : Flags.Key := .hereditary (.pattern 4 13 33647) 8
theorem row621_agrees : matchesRow row621 key621 = true := by decide +kernel
def key622 : Flags.Key := .hereditary (.pattern 4 30 40951) 12
theorem row622_agrees : matchesRow row622 key622 = true := by decide +kernel
def key623 : Flags.Key := .hereditary (.pattern 4 7 54741) 8
theorem row623_agrees : matchesRow row623 key623 = true := by decide +kernel
def key624 : Flags.Key := .hereditary (.pattern 4 13 31127) 8
theorem row624_agrees : matchesRow row624 key624 = true := by decide +kernel
def key625 : Flags.Key := .hereditary (.pattern 4 31 29467) 6
theorem row625_agrees : matchesRow row625 key625 = true := by decide +kernel
def key626 : Flags.Key := .hereditary (.pattern 4 15 56611) 8
theorem row626_agrees : matchesRow row626 key626 = true := by decide +kernel
def key627 : Flags.Key := .hereditary (.pattern 4 13 13043) 8
theorem row627_agrees : matchesRow row627 key627 = true := by decide +kernel
def key628 : Flags.Key := .hereditary (.pattern 4 11 6513) 6
theorem row628_agrees : matchesRow row628 key628 = true := by decide +kernel
def key629 : Flags.Key := .hereditary (.pattern 4 31 10719) 8
theorem row629_agrees : matchesRow row629 key629 = true := by decide +kernel
def key630 : Flags.Key := .hereditary (.pattern 4 3 11927) 8
theorem row630_agrees : matchesRow row630 key630 = true := by decide +kernel
def key631 : Flags.Key := .hereditary (.pattern 4 13 32487) 12
theorem row631_agrees : matchesRow row631 key631 = true := by decide +kernel
def key632 : Flags.Key := .hereditary (.pattern 4 15 8103) 10
theorem row632_agrees : matchesRow row632 key632 = true := by decide +kernel
def key633 : Flags.Key := .hereditary (.pattern 4 31 10463) 8
theorem row633_agrees : matchesRow row633 key633 = true := by decide +kernel
def key634 : Flags.Key := .hereditary (.pattern 4 7 9119) 8
theorem row634_agrees : matchesRow row634 key634 = true := by decide +kernel
def key635 : Flags.Key := .hereditary (.pattern 4 13 33663) 8
theorem row635_agrees : matchesRow row635 key635 = true := by decide +kernel
def key636 : Flags.Key := .hereditary (.pattern 4 12 49151) 14
theorem row636_agrees : matchesRow row636 key636 = true := by decide +kernel
def key637 : Flags.Key := .hereditary (.pattern 4 15 55603) 8
theorem row637_agrees : matchesRow row637 key637 = true := by decide +kernel
def key638 : Flags.Key := .hereditary (.pattern 4 7 54337) 6
theorem row638_agrees : matchesRow row638 key638 = true := by decide +kernel
def key639 : Flags.Key := .hereditary (.pattern 4 15 24483) 10
theorem row639_agrees : matchesRow row639 key639 = true := by decide +kernel
end Reed.Bitmap
