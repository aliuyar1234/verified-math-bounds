import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key640 : Flags.Key := .hereditary (.pattern 4 31 46455) 10
theorem row640_agrees : matchesRow row640 key640 = true := by decide +kernel
def key641 : Flags.Key := .hereditary (.pattern 4 13 919) 6
theorem row641_agrees : matchesRow row641 key641 = true := by decide +kernel
def key642 : Flags.Key := .square 2 1 1000 [0,-327,72,327,0,0,-308,-72,308,0,0,-491,196,491,0,0,117,-196,-117,0]
theorem row642_agrees : matchesRow row642 key642 = true := by decide +kernel
def key643 : Flags.Key := .square 2 0 1000 [64,-44,-127,-44,-132,-3,386,-127,386,199,-187,56,9,56,25,-677,224,9,224,-71]
theorem row643_agrees : matchesRow row643 key643 = true := by decide +kernel
def key644 : Flags.Key := .square 4 30 1000 [0,-337,-337,-461,337,0,0,-175,337,0,0,-175,461,175,175,0]
theorem row644_agrees : matchesRow row644 key644 = true := by decide +kernel
def key645 : Flags.Key := .square 4 13 1000 [0,-172,172,0,87,669,45,-5,-87,-45,-669,5,0,118,-118,0]
theorem row645_agrees : matchesRow row645 key645 = true := by decide +kernel
def key646 : Flags.Key := .square 4 3 1000 [-387,-30,125,360,125,360,413,235,460,37,-100,36,-100,36,296,-94]
theorem row646_agrees : matchesRow row646 key646 = true := by decide +kernel
def key647 : Flags.Key := .square 2 1 1000 [0,-433,71,433,0,0,41,-71,-41,0,0,-176,515,176,0,0,94,-515,-94,0]
theorem row647_agrees : matchesRow row647 key647 = true := by decide +kernel
def key648 : Flags.Key := .split (.pattern 4 63 60072) 50 false true true
theorem row648_agrees : matchesRow row648 key648 = true := by decide +kernel
def key649 : Flags.Key := .square 4 3 1000 [-423,102,82,465,82,465,419,91,-258,122,-80,-68,-80,-68,254,114]
theorem row649_agrees : matchesRow row649 key649 = true := by decide +kernel
def key650 : Flags.Key := .square 2 1 1000 [0,-174,4,174,0,0,-64,-4,64,0,0,-544,401,544,0,0,94,-401,-94,0]
theorem row650_agrees : matchesRow row650 key650 = true := by decide +kernel
def key651 : Flags.Key := .hereditary (.pattern 4 31 14201) 6
theorem row651_agrees : matchesRow row651 key651 = true := by decide +kernel
def key652 : Flags.Key := .square 2 1 1000 [-315,-59,-167,-59,252,213,-71,-167,-71,-256,84,352,16,352,174,572,97,16,97,-148]
theorem row652_agrees : matchesRow row652 key652 = true := by decide +kernel
def key653 : Flags.Key := .hereditary (.pattern 4 30 38775) 10
theorem row653_agrees : matchesRow row653 key653 = true := by decide +kernel
def key654 : Flags.Key := .hereditary (.pattern 4 13 62335) 12
theorem row654_agrees : matchesRow row654 key654 = true := by decide +kernel
def key655 : Flags.Key := .hereditary (.pattern 4 15 12191) 10
theorem row655_agrees : matchesRow row655 key655 = true := by decide +kernel
def key656 : Flags.Key := .hereditary (.pattern 4 3 65239) 12
theorem row656_agrees : matchesRow row656 key656 = true := by decide +kernel
def key657 : Flags.Key := .hereditary (.pattern 4 63 6887) 6
theorem row657_agrees : matchesRow row657 key657 = true := by decide +kernel
def key658 : Flags.Key := .hereditary (.pattern 4 3 24021) 8
theorem row658_agrees : matchesRow row658 key658 = true := by decide +kernel
def key659 : Flags.Key := .hereditary (.pattern 4 12 32767) 14
theorem row659_agrees : matchesRow row659 key659 = true := by decide +kernel
def key660 : Flags.Key := .square 2 1 1000 [291,94,103,94,-278,-153,-324,103,-324,103,114,-156,-231,-156,34,-561,130,-231,130,191]
theorem row660_agrees : matchesRow row660 key660 = true := by decide +kernel
def key661 : Flags.Key := .hereditary (.pattern 4 15 23345) 6
theorem row661_agrees : matchesRow row661 key661 = true := by decide +kernel
def key662 : Flags.Key := .square 2 1 1000 [430,-9,-31,-9,-451,-29,-18,-31,-18,-219,-134,-264,-7,-264,314,-386,32,-7,32,391]
theorem row662_agrees : matchesRow row662 key662 = true := by decide +kernel
def key663 : Flags.Key := .square 0 0 1000 [-520,779,-18,-350]
theorem row663_agrees : matchesRow row663 key663 = true := by decide +kernel
def key664 : Flags.Key := .hereditary (.pattern 4 31 11471) 8
theorem row664_agrees : matchesRow row664 key664 = true := by decide +kernel
def key665 : Flags.Key := .hereditary (.pattern 4 12 18711) 6
theorem row665_agrees : matchesRow row665 key665 = true := by decide +kernel
def key666 : Flags.Key := .hereditary (.pattern 4 13 32751) 14
theorem row666_agrees : matchesRow row666 key666 = true := by decide +kernel
def key667 : Flags.Key := .hereditary (.pattern 4 11 24503) 12
theorem row667_agrees : matchesRow row667 key667 = true := by decide +kernel
def key668 : Flags.Key := .hereditary (.pattern 4 63 11471) 6
theorem row668_agrees : matchesRow row668 key668 = true := by decide +kernel
def key669 : Flags.Key := .square 2 0 1000 [230,-185,-32,-185,-61,115,140,-32,140,27,-688,70,154,70,-332,418,-41,154,-41,11]
theorem row669_agrees : matchesRow row669 key669 = true := by decide +kernel
def key670 : Flags.Key := .hereditary (.pattern 4 31 7919) 10
theorem row670_agrees : matchesRow row670 key670 = true := by decide +kernel
def key671 : Flags.Key := .split (.pattern 4 31 34944) 25 false true true
theorem row671_agrees : matchesRow row671 key671 = true := by decide +kernel
def key672 : Flags.Key := .hereditary (.pattern 4 15 32005) 6
theorem row672_agrees : matchesRow row672 key672 = true := by decide +kernel
def key673 : Flags.Key := .square 2 1 1000 [-363,83,-96,83,347,-487,-8,-96,-8,-42,-77,356,67,356,-43,322,-132,67,-132,-261]
theorem row673_agrees : matchesRow row673 key673 = true := by decide +kernel
def key674 : Flags.Key := .hereditary (.pattern 4 12 2183) 4
theorem row674_agrees : matchesRow row674 key674 = true := by decide +kernel
def key675 : Flags.Key := .hereditary (.pattern 4 15 8115) 10
theorem row675_agrees : matchesRow row675 key675 = true := by decide +kernel
def key676 : Flags.Key := .hereditary (.pattern 4 13 947) 6
theorem row676_agrees : matchesRow row676 key676 = true := by decide +kernel
def key677 : Flags.Key := .hereditary (.pattern 4 3 16255) 12
theorem row677_agrees : matchesRow row677 key677 = true := by decide +kernel
def key678 : Flags.Key := .hereditary (.pattern 4 31 28987) 6
theorem row678_agrees : matchesRow row678 key678 = true := by decide +kernel
def key679 : Flags.Key := .hereditary (.pattern 4 31 29529) 6
theorem row679_agrees : matchesRow row679 key679 = true := by decide +kernel
def key680 : Flags.Key := .hereditary (.pattern 4 13 28399) 12
theorem row680_agrees : matchesRow row680 key680 = true := by decide +kernel
def key681 : Flags.Key := .hereditary (.pattern 4 13 33055) 6
theorem row681_agrees : matchesRow row681 key681 = true := by decide +kernel
def key682 : Flags.Key := .hereditary (.pattern 4 12 57183) 12
theorem row682_agrees : matchesRow row682 key682 = true := by decide +kernel
def key683 : Flags.Key := .hereditary (.pattern 4 12 4047) 10
theorem row683_agrees : matchesRow row683 key683 = true := by decide +kernel
def key684 : Flags.Key := .hereditary (.pattern 4 15 56679) 10
theorem row684_agrees : matchesRow row684 key684 = true := by decide +kernel
def key685 : Flags.Key := .hereditary (.pattern 4 31 26783) 8
theorem row685_agrees : matchesRow row685 key685 = true := by decide +kernel
def key686 : Flags.Key := .hereditary (.pattern 4 13 619) 6
theorem row686_agrees : matchesRow row686 key686 = true := by decide +kernel
def key687 : Flags.Key := .hereditary (.pattern 4 3 61039) 12
theorem row687_agrees : matchesRow row687 key687 = true := by decide +kernel
def key688 : Flags.Key := .hereditary (.pattern 4 1 16383) 14
theorem row688_agrees : matchesRow row688 key688 = true := by decide +kernel
def key689 : Flags.Key := .hereditary (.pattern 4 31 6883) 8
theorem row689_agrees : matchesRow row689 key689 = true := by decide +kernel
def key690 : Flags.Key := .hereditary (.pattern 4 31 2183) 6
theorem row690_agrees : matchesRow row690 key690 = true := by decide +kernel
def key691 : Flags.Key := .hereditary (.pattern 4 11 2859) 6
theorem row691_agrees : matchesRow row691 key691 = true := by decide +kernel
def key692 : Flags.Key := .hereditary (.pattern 4 13 60783) 12
theorem row692_agrees : matchesRow row692 key692 = true := by decide +kernel
def key693 : Flags.Key := .hereditary (.pattern 4 7 14239) 10
theorem row693_agrees : matchesRow row693 key693 = true := by decide +kernel
def key694 : Flags.Key := .hereditary (.pattern 4 15 639) 6
theorem row694_agrees : matchesRow row694 key694 = true := by decide +kernel
def key695 : Flags.Key := .hereditary (.pattern 4 3 11051) 8
theorem row695_agrees : matchesRow row695 key695 = true := by decide +kernel
def key696 : Flags.Key := .hereditary (.pattern 4 3 64983) 12
theorem row696_agrees : matchesRow row696 key696 = true := by decide +kernel
def key697 : Flags.Key := .hereditary (.pattern 4 13 28527) 12
theorem row697_agrees : matchesRow row697 key697 = true := by decide +kernel
def key698 : Flags.Key := .hereditary (.pattern 4 13 635) 6
theorem row698_agrees : matchesRow row698 key698 = true := by decide +kernel
def key699 : Flags.Key := .hereditary (.pattern 4 31 15557) 8
theorem row699_agrees : matchesRow row699 key699 = true := by decide +kernel
def key700 : Flags.Key := .hereditary (.pattern 4 12 3791) 10
theorem row700_agrees : matchesRow row700 key700 = true := by decide +kernel
def key701 : Flags.Key := .square 2 1 1000 [0,-96,162,96,0,0,-364,-162,364,0,0,-519,175,519,0,0,-177,-175,177,0]
theorem row701_agrees : matchesRow row701 key701 = true := by decide +kernel
def key702 : Flags.Key := .square 2 0 1000 [0,27,-608,-27,0,0,285,608,-285,0,0,207,25,-207,0,0,-70,-25,70,0]
theorem row702_agrees : matchesRow row702 key702 = true := by decide +kernel
def key703 : Flags.Key := .square 4 30 1000 [0,0,0,-690,0,0,0,110,0,0,0,110,690,-110,-110,0]
theorem row703_agrees : matchesRow row703 key703 = true := by decide +kernel
end Reed.Bitmap
