import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key1024 : Flags.Key := .hereditary (.pattern 4 15 55191) 12
theorem row1024_agrees : matchesRow row1024 key1024 = true := by decide +kernel
def key1025 : Flags.Key := .square 2 0 1000 [-186,158,-199,158,110,-245,-203,-199,-203,-195,538,43,-135,43,324,-363,106,-135,106,-234]
theorem row1025_agrees : matchesRow row1025 key1025 = true := by decide +kernel
def key1026 : Flags.Key := .hereditary (.pattern 4 13 8151) 10
theorem row1026_agrees : matchesRow row1026 key1026 = true := by decide +kernel
def key1027 : Flags.Key := .hereditary (.pattern 4 11 35701) 8
theorem row1027_agrees : matchesRow row1027 key1027 = true := by decide +kernel
def key1028 : Flags.Key := .square 2 1 1000 [-129,-111,101,-111,209,172,-39,101,-39,706,-10,140,49,140,-143,161,216,49,216,-424]
theorem row1028_agrees : matchesRow row1028 key1028 = true := by decide +kernel
def key1029 : Flags.Key := .hereditary (.pattern 4 12 6887) 10
theorem row1029_agrees : matchesRow row1029 key1029 = true := by decide +kernel
def key1030 : Flags.Key := .hereditary (.pattern 4 31 30585) 8
theorem row1030_agrees : matchesRow row1030 key1030 = true := by decide +kernel
def key1031 : Flags.Key := .hereditary (.pattern 4 31 9561) 4
theorem row1031_agrees : matchesRow row1031 key1031 = true := by decide +kernel
def key1032 : Flags.Key := .square 2 1 1000 [-393,-110,218,-110,363,90,190,218,190,194,-200,210,187,210,260,331,-8,187,-8,-319]
theorem row1032_agrees : matchesRow row1032 key1032 = true := by decide +kernel
def key1033 : Flags.Key := .hereditary (.pattern 4 3 6975) 10
theorem row1033_agrees : matchesRow row1033 key1033 = true := by decide +kernel
def key1034 : Flags.Key := .hereditary (.pattern 4 11 32215) 12
theorem row1034_agrees : matchesRow row1034 key1034 = true := by decide +kernel
def key1035 : Flags.Key := .hereditary (.pattern 4 13 25519) 10
theorem row1035_agrees : matchesRow row1035 key1035 = true := by decide +kernel
def key1036 : Flags.Key := .hereditary (.pattern 4 13 32085) 10
theorem row1036_agrees : matchesRow row1036 key1036 = true := by decide +kernel
def key1037 : Flags.Key := .hereditary (.pattern 4 12 64919) 10
theorem row1037_agrees : matchesRow row1037 key1037 = true := by decide +kernel
def key1038 : Flags.Key := .square 0 0 1000 [-469,771,-313,-295]
theorem row1038_agrees : matchesRow row1038 key1038 = true := by decide +kernel
def key1039 : Flags.Key := .hereditary (.pattern 4 31 31667) 10
theorem row1039_agrees : matchesRow row1039 key1039 = true := by decide +kernel
def key1040 : Flags.Key := .hereditary (.pattern 4 7 57215) 14
theorem row1040_agrees : matchesRow row1040 key1040 = true := by decide +kernel
def key1041 : Flags.Key := .hereditary (.pattern 4 3 31959) 10
theorem row1041_agrees : matchesRow row1041 key1041 = true := by decide +kernel
def key1042 : Flags.Key := .hereditary (.pattern 4 11 34667) 8
theorem row1042_agrees : matchesRow row1042 key1042 = true := by decide +kernel
def key1043 : Flags.Key := .hereditary (.pattern 4 31 30621) 8
theorem row1043_agrees : matchesRow row1043 key1043 = true := by decide +kernel
def key1044 : Flags.Key := .hereditary (.pattern 4 15 49535) 8
theorem row1044_agrees : matchesRow row1044 key1044 = true := by decide +kernel
def key1045 : Flags.Key := .hereditary (.pattern 4 13 10239) 12
theorem row1045_agrees : matchesRow row1045 key1045 = true := by decide +kernel
def key1046 : Flags.Key := .hereditary (.pattern 4 12 59567) 10
theorem row1046_agrees : matchesRow row1046 key1046 = true := by decide +kernel
def key1047 : Flags.Key := .hereditary (.pattern 4 30 35583) 10
theorem row1047_agrees : matchesRow row1047 key1047 = true := by decide +kernel
def key1048 : Flags.Key := .hereditary (.pattern 4 11 33645) 8
theorem row1048_agrees : matchesRow row1048 key1048 = true := by decide +kernel
def key1049 : Flags.Key := .square 2 1 1000 [0,305,81,-305,0,0,387,-81,-387,0,0,375,-313,-375,0,0,110,313,-110,0]
theorem row1049_agrees : matchesRow row1049 key1049 = true := by decide +kernel
def key1050 : Flags.Key := .hereditary (.pattern 4 12 36559) 10
theorem row1050_agrees : matchesRow row1050 key1050 = true := by decide +kernel
def key1051 : Flags.Key := .square 4 3 1000 [-376,-165,-66,390,-66,390,662,95,-63,114,-25,109,-25,109,156,-64]
theorem row1051_agrees : matchesRow row1051 key1051 = true := by decide +kernel
def key1052 : Flags.Key := .square 2 1 1000 [0,286,282,-286,0,0,266,-282,-266,0,0,164,-487,-164,0,0,-64,487,64,0]
theorem row1052_agrees : matchesRow row1052 key1052 = true := by decide +kernel
def key1053 : Flags.Key := .square 4 30 1000 [0,163,163,660,-163,0,0,-75,-163,0,0,-75,-660,75,75,0]
theorem row1053_agrees : matchesRow row1053 key1053 = true := by decide +kernel
def key1054 : Flags.Key := .square 2 1 1000 [0,65,-192,-65,0,0,-173,192,173,0,0,-595,274,595,0,0,-21,-274,21,0]
theorem row1054_agrees : matchesRow row1054 key1054 = true := by decide +kernel
def key1055 : Flags.Key := .square 4 3 1000 [-32,-23,-472,183,-472,183,453,-51,-143,95,-113,1,-113,1,353,-314]
theorem row1055_agrees : matchesRow row1055 key1055 = true := by decide +kernel
def key1056 : Flags.Key := .hereditary (.pattern 4 11 40555) 8
theorem row1056_agrees : matchesRow row1056 key1056 = true := by decide +kernel
def key1057 : Flags.Key := .square 4 7 1000 [172,73,-447,-59,-447,-59,299,-53,-447,-59,299,-53,299,-53,-269,-87]
theorem row1057_agrees : matchesRow row1057 key1057 = true := by decide +kernel
def key1058 : Flags.Key := .square 2 0 1000 [0,59,40,-59,0,0,-677,-40,677,0,0,-139,-81,139,0,0,104,81,-104,0]
theorem row1058_agrees : matchesRow row1058 key1058 = true := by decide +kernel
def key1059 : Flags.Key := .hereditary (.pattern 4 3 21823) 10
theorem row1059_agrees : matchesRow row1059 key1059 = true := by decide +kernel
def key1060 : Flags.Key := .hereditary (.pattern 4 31 27583) 10
theorem row1060_agrees : matchesRow row1060 key1060 = true := by decide +kernel
def key1061 : Flags.Key := .hereditary (.pattern 4 11 6047) 12
theorem row1061_agrees : matchesRow row1061 key1061 = true := by decide +kernel
def key1062 : Flags.Key := .square 2 1 1000 [0,303,-176,-303,0,0,-138,176,138,0,0,394,-392,-394,0,0,-223,392,223,0]
theorem row1062_agrees : matchesRow row1062 key1062 = true := by decide +kernel
def key1063 : Flags.Key := .hereditary (.pattern 4 30 59807) 10
theorem row1063_agrees : matchesRow row1063 key1063 = true := by decide +kernel
def key1064 : Flags.Key := .square 2 1 1000 [0,273,-210,-273,0,0,329,210,-329,0,0,-187,-437,187,0,0,217,437,-217,0]
theorem row1064_agrees : matchesRow row1064 key1064 = true := by decide +kernel
def key1065 : Flags.Key := .hereditary (.pattern 4 15 38815) 12
theorem row1065_agrees : matchesRow row1065 key1065 = true := by decide +kernel
def key1066 : Flags.Key := .hereditary (.pattern 4 3 38763) 10
theorem row1066_agrees : matchesRow row1066 key1066 = true := by decide +kernel
def key1067 : Flags.Key := .hereditary (.pattern 4 31 16111) 10
theorem row1067_agrees : matchesRow row1067 key1067 = true := by decide +kernel
def key1068 : Flags.Key := .square 2 1 1000 [-323,-117,99,-117,314,-25,212,99,212,162,-216,287,171,287,61,515,-27,171,-27,-306]
theorem row1068_agrees : matchesRow row1068 key1068 = true := by decide +kernel
def key1069 : Flags.Key := .hereditary (.pattern 4 7 24575) 14
theorem row1069_agrees : matchesRow row1069 key1069 = true := by decide +kernel
def key1070 : Flags.Key := .hereditary (.pattern 4 13 20063) 10
theorem row1070_agrees : matchesRow row1070 key1070 = true := by decide +kernel
def key1071 : Flags.Key := .square 2 1 1000 [-445,22,176,22,431,-8,4,176,4,317,36,245,-89,245,46,272,0,-89,0,-489]
theorem row1071_agrees : matchesRow row1071 key1071 = true := by decide +kernel
def key1072 : Flags.Key := .hereditary (.pattern 4 3 54743) 10
theorem row1072_agrees : matchesRow row1072 key1072 = true := by decide +kernel
def key1073 : Flags.Key := .hereditary (.pattern 4 31 31701) 10
theorem row1073_agrees : matchesRow row1073 key1073 = true := by decide +kernel
def key1074 : Flags.Key := .hereditary (.pattern 4 15 7091) 10
theorem row1074_agrees : matchesRow row1074 key1074 = true := by decide +kernel
def key1075 : Flags.Key := .square 4 12 1000 [-204,-307,-307,96,-307,96,520,7,-307,520,96,7,96,7,7,64]
theorem row1075_agrees : matchesRow row1075 key1075 = true := by decide +kernel
def key1076 : Flags.Key := .square 2 0 1000 [186,-117,199,-117,-157,178,29,199,29,147,-528,-100,50,-100,-320,598,45,50,45,105]
theorem row1076_agrees : matchesRow row1076 key1076 = true := by decide +kernel
def key1077 : Flags.Key := .square 2 1 1000 [260,9,-110,9,-294,364,-84,-110,-84,-262,-31,-325,-91,-325,508,-236,45,-91,45,245]
theorem row1077_agrees : matchesRow row1077 key1077 = true := by decide +kernel
def key1078 : Flags.Key := .hereditary (.pattern 4 15 24453) 10
theorem row1078_agrees : matchesRow row1078 key1078 = true := by decide +kernel
def key1079 : Flags.Key := .hereditary (.pattern 4 15 57271) 14
theorem row1079_agrees : matchesRow row1079 key1079 = true := by decide +kernel
def key1080 : Flags.Key := .hereditary (.pattern 4 7 6019) 8
theorem row1080_agrees : matchesRow row1080 key1080 = true := by decide +kernel
def key1081 : Flags.Key := .hereditary (.pattern 4 31 15565) 8
theorem row1081_agrees : matchesRow row1081 key1081 = true := by decide +kernel
def key1082 : Flags.Key := .square 0 0 1000 [-474,775,-272,-316]
theorem row1082_agrees : matchesRow row1082 key1082 = true := by decide +kernel
def key1083 : Flags.Key := .hereditary (.pattern 4 3 27607) 10
theorem row1083_agrees : matchesRow row1083 key1083 = true := by decide +kernel
def key1084 : Flags.Key := .hereditary (.pattern 4 11 10309) 4
theorem row1084_agrees : matchesRow row1084 key1084 = true := by decide +kernel
def key1085 : Flags.Key := .square 2 0 1000 [6,6,-163,6,67,-182,480,-163,480,-343,-24,67,-5,67,-126,182,-365,-5,-365,77]
theorem row1085_agrees : matchesRow row1085 key1085 = true := by decide +kernel
def key1086 : Flags.Key := .hereditary (.pattern 4 3 43563) 8
theorem row1086_agrees : matchesRow row1086 key1086 = true := by decide +kernel
def key1087 : Flags.Key := .hereditary (.pattern 4 11 34681) 8
theorem row1087_agrees : matchesRow row1087 key1087 = true := by decide +kernel
end Reed.Bitmap
