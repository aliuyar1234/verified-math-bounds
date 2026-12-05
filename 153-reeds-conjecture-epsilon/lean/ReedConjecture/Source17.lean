import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1088 : Flags.Key := .hereditary (.pattern 4 13 10191) 10
theorem row1088_agrees : matchesRow row1088 key1088 = true := by decide +kernel
def key1089 : Flags.Key := .hereditary (.pattern 4 13 1999) 8
theorem row1089_agrees : matchesRow row1089 key1089 = true := by decide +kernel
def key1090 : Flags.Key := .hereditary (.pattern 4 12 40951) 12
theorem row1090_agrees : matchesRow row1090 key1090 = true := by decide +kernel
def key1091 : Flags.Key := .hereditary (.pattern 4 12 60857) 10
theorem row1091_agrees : matchesRow row1091 key1091 = true := by decide +kernel
def key1092 : Flags.Key := .hereditary (.pattern 4 13 29603) 8
theorem row1092_agrees : matchesRow row1092 key1092 = true := by decide +kernel
def key1093 : Flags.Key := .hereditary (.pattern 4 31 315) 4
theorem row1093_agrees : matchesRow row1093 key1093 = true := by decide +kernel
def key1094 : Flags.Key := .square 2 1 1000 [-179,-81,59,-81,257,256,-95,59,-95,582,164,183,116,183,-208,45,199,116,199,-463]
theorem row1094_agrees : matchesRow row1094 key1094 = true := by decide +kernel
def key1095 : Flags.Key := .hereditary (.pattern 4 3 56789) 10
theorem row1095_agrees : matchesRow row1095 key1095 = true := by decide +kernel
def key1096 : Flags.Key := .square 2 1 1000 [-561,125,1,125,382,-286,148,1,148,3,-205,279,66,279,84,316,-160,66,-160,-131]
theorem row1096_agrees : matchesRow row1096 key1096 = true := by decide +kernel
def key1097 : Flags.Key := .hereditary (.pattern 4 15 52607) 10
theorem row1097_agrees : matchesRow row1097 key1097 = true := by decide +kernel
def key1098 : Flags.Key := .hereditary (.pattern 4 3 28219) 10
theorem row1098_agrees : matchesRow row1098 key1098 = true := by decide +kernel
def key1099 : Flags.Key := .hereditary (.pattern 4 3 27179) 8
theorem row1099_agrees : matchesRow row1099 key1099 = true := by decide +kernel
def key1100 : Flags.Key := .hereditary (.pattern 4 15 55081) 8
theorem row1100_agrees : matchesRow row1100 key1100 = true := by decide +kernel
def key1101 : Flags.Key := .hereditary (.pattern 4 13 47095) 12
theorem row1101_agrees : matchesRow row1101 key1101 = true := by decide +kernel
def key1102 : Flags.Key := .hereditary (.pattern 4 12 10735) 10
theorem row1102_agrees : matchesRow row1102 key1102 = true := by decide +kernel
def key1103 : Flags.Key := .hereditary (.pattern 4 31 24857) 4
theorem row1103_agrees : matchesRow row1103 key1103 = true := by decide +kernel
def key1104 : Flags.Key := .hereditary (.pattern 4 7 33663) 10
theorem row1104_agrees : matchesRow row1104 key1104 = true := by decide +kernel
def key1105 : Flags.Key := .square 2 1 1000 [0,135,296,-135,0,0,99,-296,-99,0,0,505,-358,-505,0,0,25,358,-25,0]
theorem row1105_agrees : matchesRow row1105 key1105 = true := by decide +kernel
def key1106 : Flags.Key := .square 2 0 1000 [0,-33,-182,33,0,0,-661,182,661,0,0,142,81,-142,0,0,-40,-81,40,0]
theorem row1106_agrees : matchesRow row1106 key1106 = true := by decide +kernel
def key1107 : Flags.Key := .square 2 1 1000 [0,207,-47,-207,0,0,410,47,-410,0,0,189,-473,-189,0,0,163,473,-163,0]
theorem row1107_agrees : matchesRow row1107 key1107 = true := by decide +kernel
def key1108 : Flags.Key := .square 4 30 1000 [0,-306,-306,554,306,0,0,57,306,0,0,57,-554,-57,-57,0]
theorem row1108_agrees : matchesRow row1108 key1108 = true := by decide +kernel
def key1109 : Flags.Key := .square 4 31 1000 [0,155,-155,0,0,9,-9,0,0,9,-9,0,0,-690,690,0]
theorem row1109_agrees : matchesRow row1109 key1109 = true := by decide +kernel
def key1110 : Flags.Key := .split (.pattern 4 31 60104) 50 false true true
theorem row1110_agrees : matchesRow row1110 key1110 = true := by decide +kernel
def key1111 : Flags.Key := .hereditary (.pattern 4 31 27615) 10
theorem row1111_agrees : matchesRow row1111 key1111 = true := by decide +kernel
def key1112 : Flags.Key := .square 4 15 1000 [2,-698,-67,-100,-67,-100,65,592,-55,-65,-191,-21,-191,-21,-212,43]
theorem row1112_agrees : matchesRow row1112 key1112 = true := by decide +kernel
def key1113 : Flags.Key := .square 2 0 1000 [-25,35,5,35,9,28,-249,5,-249,-748,70,-32,-40,-32,487,186,-19,-40,-19,173]
theorem row1113_agrees : matchesRow row1113 key1113 = true := by decide +kernel
def key1114 : Flags.Key := .square 2 1 1000 [0,328,15,-328,0,0,-384,-15,384,0,0,182,-451,-182,0,0,-89,451,89,0]
theorem row1114_agrees : matchesRow row1114 key1114 = true := by decide +kernel
def key1115 : Flags.Key := .square 2 0 1000 [-8,14,139,14,9,406,30,139,30,-110,13,-69,-2,-69,56,83,-467,-2,-467,570]
theorem row1115_agrees : matchesRow row1115 key1115 = true := by decide +kernel
def key1116 : Flags.Key := .square 2 1 1000 [403,-45,10,-45,-272,174,-283,10,-283,226,287,-122,-129,-122,-116,-448,281,-129,281,-9]
theorem row1116_agrees : matchesRow row1116 key1116 = true := by decide +kernel
def key1117 : Flags.Key := .hereditary (.pattern 4 15 16319) 12
theorem row1117_agrees : matchesRow row1117 key1117 = true := by decide +kernel
def key1118 : Flags.Key := .hereditary (.pattern 4 15 8119) 10
theorem row1118_agrees : matchesRow row1118 key1118 = true := by decide +kernel
def key1119 : Flags.Key := .square 2 0 1000 [-233,195,23,195,19,63,-178,23,-178,56,697,-178,-72,-178,351,-300,-20,-72,-20,154]
theorem row1119_agrees : matchesRow row1119 key1119 = true := by decide +kernel
def key1120 : Flags.Key := .square 2 0 1000 [180,-127,116,-127,-75,254,108,116,108,-343,-532,13,28,13,-222,569,-95,28,-95,144]
theorem row1120_agrees : matchesRow row1120 key1120 = true := by decide +kernel
def key1121 : Flags.Key := .square 2 1 1000 [370,103,-151,103,-401,-150,-83,-151,-83,-140,-189,-199,-85,-199,308,-494,-53,-85,-53,324]
theorem row1121_agrees : matchesRow row1121 key1121 = true := by decide +kernel
def key1122 : Flags.Key := .hereditary (.pattern 4 30 26879) 10
theorem row1122_agrees : matchesRow row1122 key1122 = true := by decide +kernel
def key1123 : Flags.Key := .hereditary (.pattern 4 30 29491) 8
theorem row1123_agrees : matchesRow row1123 key1123 = true := by decide +kernel
def key1124 : Flags.Key := .square 2 1 1000 [0,-411,65,411,0,0,-366,-65,366,0,0,-125,392,125,0,0,154,-392,-154,0]
theorem row1124_agrees : matchesRow row1124 key1124 = true := by decide +kernel
def key1125 : Flags.Key := .square 2 0 1000 [207,-127,-56,-127,-246,560,-124,-56,-124,-105,-610,17,71,17,146,17,188,71,188,165]
theorem row1125_agrees : matchesRow row1125 key1125 = true := by decide +kernel
def key1126 : Flags.Key := .square 0 0 1000 [-497,791,-285,-213]
theorem row1126_agrees : matchesRow row1126 key1126 = true := by decide +kernel
def key1127 : Flags.Key := .square 2 1 1000 [-335,-62,66,-62,270,-71,146,66,146,45,-284,-1,151,-1,257,724,-23,151,-23,-179]
theorem row1127_agrees : matchesRow row1127 key1127 = true := by decide +kernel
def key1128 : Flags.Key := .hereditary (.pattern 4 13 1791) 10
theorem row1128_agrees : matchesRow row1128 key1128 = true := by decide +kernel
def key1129 : Flags.Key := .square 2 1 1000 [-272,-150,158,-150,319,314,273,158,273,156,-198,156,81,156,110,365,51,81,51,-454]
theorem row1129_agrees : matchesRow row1129 key1129 = true := by decide +kernel
def key1130 : Flags.Key := .hereditary (.pattern 4 11 32363) 8
theorem row1130_agrees : matchesRow row1130 key1130 = true := by decide +kernel
def key1131 : Flags.Key := .hereditary (.pattern 4 30 38801) 8
theorem row1131_agrees : matchesRow row1131 key1131 = true := by decide +kernel
def key1132 : Flags.Key := .hereditary (.pattern 4 13 29611) 10
theorem row1132_agrees : matchesRow row1132 key1132 = true := by decide +kernel
def key1133 : Flags.Key := .hereditary (.pattern 4 31 14223) 8
theorem row1133_agrees : matchesRow row1133 key1133 = true := by decide +kernel
def key1134 : Flags.Key := .hereditary (.pattern 4 3 27799) 8
theorem row1134_agrees : matchesRow row1134 key1134 = true := by decide +kernel
def key1135 : Flags.Key := .hereditary (.pattern 4 1 63359) 14
theorem row1135_agrees : matchesRow row1135 key1135 = true := by decide +kernel
def key1136 : Flags.Key := .hereditary (.pattern 4 13 33663) 10
theorem row1136_agrees : matchesRow row1136 key1136 = true := by decide +kernel
def key1137 : Flags.Key := .square 2 1 1000 [-323,-79,-14,-79,349,75,-6,-14,-6,298,-34,387,28,387,-54,440,62,28,62,-400]
theorem row1137_agrees : matchesRow row1137 key1137 = true := by decide +kernel
def key1138 : Flags.Key := .split (.pattern 4 12 10518) 25 false true true
theorem row1138_agrees : matchesRow row1138 key1138 = true := by decide +kernel
def key1139 : Flags.Key := .hereditary (.pattern 4 31 30589) 8
theorem row1139_agrees : matchesRow row1139 key1139 = true := by decide +kernel
def key1140 : Flags.Key := .hereditary (.pattern 4 15 38551) 10
theorem row1140_agrees : matchesRow row1140 key1140 = true := by decide +kernel
def key1141 : Flags.Key := .square 2 0 1000 [-162,134,-179,134,44,244,-158,-179,-158,-282,476,-25,-55,-25,462,-476,-58,-55,-58,48]
theorem row1141_agrees : matchesRow row1141 key1141 = true := by decide +kernel
def key1142 : Flags.Key := .hereditary (.pattern 4 11 48719) 8
theorem row1142_agrees : matchesRow row1142 key1142 = true := by decide +kernel
def key1143 : Flags.Key := .hereditary (.pattern 4 12 59583) 10
theorem row1143_agrees : matchesRow row1143 key1143 = true := by decide +kernel
def key1144 : Flags.Key := .hereditary (.pattern 4 1 59391) 14
theorem row1144_agrees : matchesRow row1144 key1144 = true := by decide +kernel
def key1145 : Flags.Key := .square 2 1 1000 [-299,-52,149,-52,292,220,147,149,147,551,126,176,214,176,-267,-30,57,214,57,-365]
theorem row1145_agrees : matchesRow row1145 key1145 = true := by decide +kernel
def key1146 : Flags.Key := .hereditary (.pattern 4 7 6823) 8
theorem row1146_agrees : matchesRow row1146 key1146 = true := by decide +kernel
def key1147 : Flags.Key := .hereditary (.pattern 4 31 10107) 6
theorem row1147_agrees : matchesRow row1147 key1147 = true := by decide +kernel
def key1148 : Flags.Key := .hereditary (.pattern 4 31 12283) 10
theorem row1148_agrees : matchesRow row1148 key1148 = true := by decide +kernel
def key1149 : Flags.Key := .square 0 0 1000 [-383,709,-584,-101]
theorem row1149_agrees : matchesRow row1149 key1149 = true := by decide +kernel
def key1150 : Flags.Key := .hereditary (.pattern 4 3 16191) 10
theorem row1150_agrees : matchesRow row1150 key1150 = true := by decide +kernel
def key1151 : Flags.Key := .hereditary (.pattern 4 11 39541) 8
theorem row1151_agrees : matchesRow row1151 key1151 = true := by decide +kernel
end Reed.Bitmap
