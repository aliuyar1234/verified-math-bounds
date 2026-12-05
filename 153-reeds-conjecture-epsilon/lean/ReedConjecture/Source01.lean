import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key64 : Flags.Key := .hereditary (.pattern 4 30 62295) 12
theorem row64_agrees : matchesRow row64 key64 = true := by decide +kernel
def key65 : Flags.Key := .hereditary (.pattern 4 3 575) 10
theorem row65_agrees : matchesRow row65 key65 = true := by decide +kernel
def key66 : Flags.Key := .split (.pattern 4 15 61312) 35 false false false
theorem row66_agrees : matchesRow row66 key66 = true := by decide +kernel
def key67 : Flags.Key := .hereditary (.pattern 4 15 54527) 14
theorem row67_agrees : matchesRow row67 key67 = true := by decide +kernel
def key68 : Flags.Key := .hereditary (.pattern 4 11 11263) 16
theorem row68_agrees : matchesRow row68 key68 = true := by decide +kernel
def key69 : Flags.Key := .hereditary (.pattern 4 13 59391) 14
theorem row69_agrees : matchesRow row69 key69 = true := by decide +kernel
def key70 : Flags.Key := .hereditary (.pattern 4 7 6079) 12
theorem row70_agrees : matchesRow row70 key70 = true := by decide +kernel
def key71 : Flags.Key := .split (.pattern 4 13 34244) 12 false false false
theorem row71_agrees : matchesRow row71 key71 = true := by decide +kernel
def key72 : Flags.Key := .hereditary (.pattern 4 3 19327) 12
theorem row72_agrees : matchesRow row72 key72 = true := by decide +kernel
def key73 : Flags.Key := .hereditary (.pattern 4 31 32767) 12
theorem row73_agrees : matchesRow row73 key73 = true := by decide +kernel
def key74 : Flags.Key := .hereditary (.pattern 4 15 11263) 12
theorem row74_agrees : matchesRow row74 key74 = true := by decide +kernel
def key75 : Flags.Key := .hereditary (.pattern 4 3 2367) 10
theorem row75_agrees : matchesRow row75 key75 = true := by decide +kernel
def key76 : Flags.Key := .hereditary (.pattern 4 3 24063) 16
theorem row76_agrees : matchesRow row76 key76 = true := by decide +kernel
def key77 : Flags.Key := .hereditary (.pattern 4 31 28671) 10
theorem row77_agrees : matchesRow row77 key77 = true := by decide +kernel
def key78 : Flags.Key := .hereditary (.pattern 4 13 49919) 12
theorem row78_agrees : matchesRow row78 key78 = true := by decide +kernel
def key79 : Flags.Key := .hereditary (.pattern 4 13 48943) 14
theorem row79_agrees : matchesRow row79 key79 = true := by decide +kernel
def key80 : Flags.Key := .hereditary (.pattern 4 3 24191) 12
theorem row80_agrees : matchesRow row80 key80 = true := by decide +kernel
def key81 : Flags.Key := .split (.pattern 4 15 60328) 35 false false false
theorem row81_agrees : matchesRow row81 key81 = true := by decide +kernel
def key82 : Flags.Key := .hereditary (.pattern 4 13 57983) 10
theorem row82_agrees : matchesRow row82 key82 = true := by decide +kernel
def key83 : Flags.Key := .hereditary (.pattern 4 1 38895) 16
theorem row83_agrees : matchesRow row83 key83 = true := by decide +kernel
def key84 : Flags.Key := .hereditary (.pattern 4 15 32255) 14
theorem row84_agrees : matchesRow row84 key84 = true := by decide +kernel
def key85 : Flags.Key := .hereditary (.pattern 4 13 42703) 12
theorem row85_agrees : matchesRow row85 key85 = true := by decide +kernel
def key86 : Flags.Key := .hereditary (.pattern 4 3 3711) 12
theorem row86_agrees : matchesRow row86 key86 = true := by decide +kernel
def key87 : Flags.Key := .hereditary (.pattern 4 15 12287) 12
theorem row87_agrees : matchesRow row87 key87 = true := by decide +kernel
def key88 : Flags.Key := .hereditary (.pattern 4 15 60671) 16
theorem row88_agrees : matchesRow row88 key88 = true := by decide +kernel
def key89 : Flags.Key := .hereditary (.pattern 4 11 32511) 16
theorem row89_agrees : matchesRow row89 key89 = true := by decide +kernel
def key90 : Flags.Key := .hereditary (.pattern 4 7 5463) 8
theorem row90_agrees : matchesRow row90 key90 = true := by decide +kernel
def key91 : Flags.Key := .split (.pattern 4 11 60136) 50 false false false
theorem row91_agrees : matchesRow row91 key91 = true := by decide +kernel
def key92 : Flags.Key := .hereditary (.pattern 4 1 30655) 16
theorem row92_agrees : matchesRow row92 key92 = true := by decide +kernel
def key93 : Flags.Key := .split (.pattern 4 15 65512) 50 false false false
theorem row93_agrees : matchesRow row93 key93 = true := by decide +kernel
def key94 : Flags.Key := .hereditary (.pattern 4 15 32767) 14
theorem row94_agrees : matchesRow row94 key94 = true := by decide +kernel
def key95 : Flags.Key := .hereditary (.pattern 4 11 12287) 16
theorem row95_agrees : matchesRow row95 key95 = true := by decide +kernel
def key96 : Flags.Key := .hereditary (.pattern 4 1 42943) 16
theorem row96_agrees : matchesRow row96 key96 = true := by decide +kernel
def key97 : Flags.Key := .hereditary (.pattern 4 30 59839) 14
theorem row97_agrees : matchesRow row97 key97 = true := by decide +kernel
def key98 : Flags.Key := .hereditary (.pattern 4 15 28671) 14
theorem row98_agrees : matchesRow row98 key98 = true := by decide +kernel
def key99 : Flags.Key := .split (.pattern 4 13 42436) 18 false false false
theorem row99_agrees : matchesRow row99 key99 = true := by decide +kernel
def key100 : Flags.Key := .hereditary (.pattern 4 7 7099) 12
theorem row100_agrees : matchesRow row100 key100 = true := by decide +kernel
def key101 : Flags.Key := .split (.pattern 4 15 60296) 35 false false false
theorem row101_agrees : matchesRow row101 key101 = true := by decide +kernel
def key102 : Flags.Key := .split (.pattern 4 13 39104) 18 false false false
theorem row102_agrees : matchesRow row102 key102 = true := by decide +kernel
def key103 : Flags.Key := .hereditary (.pattern 4 1 56799) 16
theorem row103_agrees : matchesRow row103 key103 = true := by decide +kernel
def key104 : Flags.Key := .hereditary (.pattern 4 3 24575) 16
theorem row104_agrees : matchesRow row104 key104 = true := by decide +kernel
def key105 : Flags.Key := .hereditary (.pattern 4 13 6903) 12
theorem row105_agrees : matchesRow row105 key105 = true := by decide +kernel
def key106 : Flags.Key := .hereditary (.pattern 4 7 895) 12
theorem row106_agrees : matchesRow row106 key106 = true := by decide +kernel
def key107 : Flags.Key := .hereditary (.pattern 4 13 57471) 10
theorem row107_agrees : matchesRow row107 key107 = true := by decide +kernel
def key108 : Flags.Key := .split (.pattern 4 15 61344) 35 false false false
theorem row108_agrees : matchesRow row108 key108 = true := by decide +kernel
def key109 : Flags.Key := .hereditary (.pattern 4 1 43951) 16
theorem row109_agrees : matchesRow row109 key109 = true := by decide +kernel
def key110 : Flags.Key := .square 2 1 100 [0,-2,2,2,0,0,-40,-2,40,0,0,56,-15,-56,0,0,1,15,-1,0]
theorem row110_agrees : matchesRow row110 key110 = true := by decide +kernel
def key111 : Flags.Key := .hereditary (.pattern 4 15 11263) 10
theorem row111_agrees : matchesRow row111 key111 = true := by decide +kernel
def key112 : Flags.Key := .hereditary (.degree 100 false) 7
theorem row112_agrees : matchesRow row112 key112 = true := by decide +kernel
def key113 : Flags.Key := .split (.pattern 4 63 59520) 25 false true true
theorem row113_agrees : matchesRow row113 key113 = true := by decide +kernel
def key114 : Flags.Key := .square 2 1 1000 [0,158,-5,-158,0,0,357,5,-357,0,0,529,-257,-529,0,0,37,257,-37,0]
theorem row114_agrees : matchesRow row114 key114 = true := by decide +kernel
def key115 : Flags.Key := .hereditary (.pattern 4 3 55167) 12
theorem row115_agrees : matchesRow row115 key115 = true := by decide +kernel
def key116 : Flags.Key := .square 4 12 1000 [0,-2,-705,0,705,0,0,0,2,0,0,-55,0,55,0,0]
theorem row116_agrees : matchesRow row116 key116 = true := by decide +kernel
def key117 : Flags.Key := .split (.pattern 4 63 32768) 12 false true true
theorem row117_agrees : matchesRow row117 key117 = true := by decide +kernel
def key118 : Flags.Key := .hereditary (.pattern 4 7 65535) 14
theorem row118_agrees : matchesRow row118 key118 = true := by decide +kernel
def key119 : Flags.Key := .square 4 3 1000 [75,-163,-508,281,-508,281,311,-276,-54,170,-27,-74,-27,-74,194,-198]
theorem row119_agrees : matchesRow row119 key119 = true := by decide +kernel
def key120 : Flags.Key := .hereditary (.pattern 4 63 38783) 12
theorem row120_agrees : matchesRow row120 key120 = true := by decide +kernel
def key121 : Flags.Key := .square 2 0 1000 [0,43,-448,-43,0,0,524,448,-524,0,0,124,-58,-124,0,0,63,58,-63,0]
theorem row121_agrees : matchesRow row121 key121 = true := by decide +kernel
def key122 : Flags.Key := .square 2 1 1000 [0,328,90,-328,0,0,-388,-90,388,0,0,3,-419,-3,0,0,-243,419,243,0]
theorem row122_agrees : matchesRow row122 key122 = true := by decide +kernel
def key123 : Flags.Key := .hereditary (.pattern 4 0 32767) 14
theorem row123_agrees : matchesRow row123 key123 = true := by decide +kernel
def key124 : Flags.Key := .hereditary (.pattern 4 31 27135) 10
theorem row124_agrees : matchesRow row124 key124 = true := by decide +kernel
def key125 : Flags.Key := .square 4 1 1000 [204,-144,-144,-235,-609,128,128,156,-609,128,128,156,74,26,26,9]
theorem row125_agrees : matchesRow row125 key125 = true := by decide +kernel
def key126 : Flags.Key := .square 4 1 1000 [0,0,0,0,567,-187,-187,-329,-567,187,187,329,0,0,0,0]
theorem row126_agrees : matchesRow row126 key126 = true := by decide +kernel
def key127 : Flags.Key := .square 2 1 1000 [0,379,-11,-379,0,0,210,11,-210,0,0,88,-552,-88,0,0,17,552,-17,0]
theorem row127_agrees : matchesRow row127 key127 = true := by decide +kernel
end Reed.Bitmap
