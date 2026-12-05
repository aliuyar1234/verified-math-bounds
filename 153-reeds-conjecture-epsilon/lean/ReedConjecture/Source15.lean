import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key960 : Flags.Key := .square 2 1 1000 [302,37,-193,37,-362,296,-149,-193,-149,174,322,-99,-22,-99,123,-544,144,-22,144,248]
theorem row960_agrees : matchesRow row960 key960 = true := by decide +kernel
def key961 : Flags.Key := .square 2 1 1000 [377,96,-119,96,-350,-6,-242,-119,-242,79,153,-284,-257,-284,106,-428,96,-257,96,187]
theorem row961_agrees : matchesRow row961 key961 = true := by decide +kernel
def key962 : Flags.Key := .square 2 1 1000 [0,-175,65,175,0,0,-57,-65,57,0,0,-565,344,565,0,0,157,-344,-157,0]
theorem row962_agrees : matchesRow row962 key962 = true := by decide +kernel
def key963 : Flags.Key := .square 0 0 1000 [-448,770,-326,-318]
theorem row963_agrees : matchesRow row963 key963 = true := by decide +kernel
def key964 : Flags.Key := .square 2 1 1000 [0,268,189,-268,0,0,179,-189,-179,0,0,236,-552,-236,0,0,14,552,-14,0]
theorem row964_agrees : matchesRow row964 key964 = true := by decide +kernel
def key965 : Flags.Key := .hereditary (.pattern 4 15 56691) 10
theorem row965_agrees : matchesRow row965 key965 = true := by decide +kernel
def key966 : Flags.Key := .square 2 1 1000 [453,-94,105,-94,-384,378,-103,105,-103,70,-84,-246,-71,-246,8,-407,216,-71,216,203]
theorem row966_agrees : matchesRow row966 key966 = true := by decide +kernel
def key967 : Flags.Key := .hereditary (.pattern 4 15 10623) 8
theorem row967_agrees : matchesRow row967 key967 = true := by decide +kernel
def key968 : Flags.Key := .square 2 0 1000 [-183,71,-7,71,171,-299,104,-7,104,15,540,66,32,66,134,-647,51,32,51,-267]
theorem row968_agrees : matchesRow row968 key968 = true := by decide +kernel
def key969 : Flags.Key := .square 2 1 1000 [-172,-144,88,-144,213,172,45,88,45,440,-132,219,-144,219,98,507,188,-144,188,-385]
theorem row969_agrees : matchesRow row969 key969 = true := by decide +kernel
def key970 : Flags.Key := .square 2 0 1000 [-88,92,38,92,2,-94,-484,38,-484,101,263,-105,-78,-105,255,-194,357,-78,357,-152]
theorem row970_agrees : matchesRow row970 key970 = true := by decide +kernel
def key971 : Flags.Key := .hereditary (.pattern 4 31 61727) 10
theorem row971_agrees : matchesRow row971 key971 = true := by decide +kernel
def key972 : Flags.Key := .hereditary (.pattern 4 3 27519) 12
theorem row972_agrees : matchesRow row972 key972 = true := by decide +kernel
def key973 : Flags.Key := .square 2 1 1000 [317,19,-56,19,-360,-99,76,-56,76,-538,-141,-203,-67,-203,37,-225,-70,-67,-70,529]
theorem row973_agrees : matchesRow row973 key973 = true := by decide +kernel
def key974 : Flags.Key := .square 2 1 1000 [289,-24,-43,-24,-181,345,-393,-43,-393,219,99,74,-17,74,-100,-533,209,-17,209,-6]
theorem row974_agrees : matchesRow row974 key974 = true := by decide +kernel
def key975 : Flags.Key := .square 2 0 1000 [-248,173,144,173,69,-11,-213,144,-213,218,724,-80,-116,-80,228,-180,-112,-116,-112,145]
theorem row975_agrees : matchesRow row975 key975 = true := by decide +kernel
def key976 : Flags.Key := .hereditary (.pattern 4 1 63423) 14
theorem row976_agrees : matchesRow row976 key976 = true := by decide +kernel
def key977 : Flags.Key := .hereditary (.pattern 4 11 38507) 8
theorem row977_agrees : matchesRow row977 key977 = true := by decide +kernel
def key978 : Flags.Key := .hereditary (.pattern 4 3 43735) 10
theorem row978_agrees : matchesRow row978 key978 = true := by decide +kernel
def key979 : Flags.Key := .hereditary (.pattern 4 31 15831) 10
theorem row979_agrees : matchesRow row979 key979 = true := by decide +kernel
def key980 : Flags.Key := .hereditary (.pattern 4 11 30833) 6
theorem row980_agrees : matchesRow row980 key980 = true := by decide +kernel
def key981 : Flags.Key := .hereditary (.pattern 4 12 60559) 10
theorem row981_agrees : matchesRow row981 key981 = true := by decide +kernel
def key982 : Flags.Key := .hereditary (.pattern 4 3 15919) 10
theorem row982_agrees : matchesRow row982 key982 = true := by decide +kernel
def key983 : Flags.Key := .hereditary (.pattern 4 15 24497) 10
theorem row983_agrees : matchesRow row983 key983 = true := by decide +kernel
def key984 : Flags.Key := .hereditary (.pattern 4 13 12979) 8
theorem row984_agrees : matchesRow row984 key984 = true := by decide +kernel
def key985 : Flags.Key := .hereditary (.pattern 4 31 14235) 8
theorem row985_agrees : matchesRow row985 key985 = true := by decide +kernel
def key986 : Flags.Key := .hereditary (.pattern 4 11 44623) 8
theorem row986_agrees : matchesRow row986 key986 = true := by decide +kernel
def key987 : Flags.Key := .hereditary (.pattern 4 13 12923) 8
theorem row987_agrees : matchesRow row987 key987 = true := by decide +kernel
def key988 : Flags.Key := .hereditary (.pattern 4 13 59311) 12
theorem row988_agrees : matchesRow row988 key988 = true := by decide +kernel
def key989 : Flags.Key := .hereditary (.pattern 4 31 31699) 10
theorem row989_agrees : matchesRow row989 key989 = true := by decide +kernel
def key990 : Flags.Key := .hereditary (.pattern 4 31 7907) 8
theorem row990_agrees : matchesRow row990 key990 = true := by decide +kernel
def key991 : Flags.Key := .hereditary (.pattern 4 11 12247) 12
theorem row991_agrees : matchesRow row991 key991 = true := by decide +kernel
def key992 : Flags.Key := .hereditary (.pattern 4 13 45931) 10
theorem row992_agrees : matchesRow row992 key992 = true := by decide +kernel
def key993 : Flags.Key := .hereditary (.pattern 4 31 15043) 8
theorem row993_agrees : matchesRow row993 key993 = true := by decide +kernel
def key994 : Flags.Key := .hereditary (.pattern 4 13 52863) 12
theorem row994_agrees : matchesRow row994 key994 = true := by decide +kernel
def key995 : Flags.Key := .hereditary (.pattern 3 0 127) 15
theorem row995_agrees : matchesRow row995 key995 = true := by decide +kernel
def key996 : Flags.Key := .square 4 30 1000 [0,49,49,-696,-49,0,0,72,-49,0,0,72,696,-72,-72,0]
theorem row996_agrees : matchesRow row996 key996 = true := by decide +kernel
def key997 : Flags.Key := .hereditary (.pattern 4 1 32639) 14
theorem row997_agrees : matchesRow row997 key997 = true := by decide +kernel
def key998 : Flags.Key := .square 4 15 1000 [-74,693,173,26,173,26,-42,-601,13,65,114,-19,114,-19,42,240]
theorem row998_agrees : matchesRow row998 key998 = true := by decide +kernel
def key999 : Flags.Key := .square 2 1 1000 [0,335,-20,-335,0,0,239,20,-239,0,0,210,-519,-210,0,0,131,519,-131,0]
theorem row999_agrees : matchesRow row999 key999 = true := by decide +kernel
def key1000 : Flags.Key := .hereditary (.pattern 4 15 16003) 8
theorem row1000_agrees : matchesRow row1000 key1000 = true := by decide +kernel
def key1001 : Flags.Key := .square 4 1 1000 [-320,161,161,395,575,11,11,-12,575,11,11,-12,-78,-21,-21,146]
theorem row1001_agrees : matchesRow row1001 key1001 = true := by decide +kernel
def key1002 : Flags.Key := .split (.pattern 4 12 278) 7 false true true
theorem row1002_agrees : matchesRow row1002 key1002 = true := by decide +kernel
def key1003 : Flags.Key := .square 2 1 1000 [0,196,-86,-196,0,0,-91,86,91,0,0,510,-417,-510,0,0,-107,417,107,0]
theorem row1003_agrees : matchesRow row1003 key1003 = true := by decide +kernel
def key1004 : Flags.Key := .square 2 0 1000 [-110,112,-151,112,54,24,353,-151,353,-118,319,-25,-41,-25,-6,-74,-486,-41,-486,258]
theorem row1004_agrees : matchesRow row1004 key1004 = true := by decide +kernel
def key1005 : Flags.Key := .square 2 0 1000 [-129,120,-1,120,34,40,-132,-1,-132,151,380,-93,-79,-93,354,-747,82,-79,82,-152]
theorem row1005_agrees : matchesRow row1005 key1005 = true := by decide +kernel
def key1006 : Flags.Key := .square 2 0 1000 [107,-75,137,-75,-117,73,-291,137,-291,224,-300,-76,42,-76,-259,617,269,42,269,-59]
theorem row1006_agrees : matchesRow row1006 key1006 = true := by decide +kernel
def key1007 : Flags.Key := .hereditary (.pattern 4 11 61049) 8
theorem row1007_agrees : matchesRow row1007 key1007 = true := by decide +kernel
def key1008 : Flags.Key := .hereditary (.pattern 4 15 16299) 10
theorem row1008_agrees : matchesRow row1008 key1008 = true := by decide +kernel
def key1009 : Flags.Key := .hereditary (.pattern 4 31 26495) 8
theorem row1009_agrees : matchesRow row1009 key1009 = true := by decide +kernel
def key1010 : Flags.Key := .square 2 1 1000 [-305,-103,42,-103,378,72,59,42,59,-186,-224,141,144,141,-15,623,69,144,69,-404]
theorem row1010_agrees : matchesRow row1010 key1010 = true := by decide +kernel
def key1011 : Flags.Key := .hereditary (.pattern 4 11 26991) 8
theorem row1011_agrees : matchesRow row1011 key1011 = true := by decide +kernel
def key1012 : Flags.Key := .hereditary (.pattern 4 3 60015) 12
theorem row1012_agrees : matchesRow row1012 key1012 = true := by decide +kernel
def key1013 : Flags.Key := .square 2 1 1000 [-375,-32,189,-32,409,-64,260,189,260,-231,11,8,113,8,-265,448,-207,113,-207,-211]
theorem row1013_agrees : matchesRow row1013 key1013 = true := by decide +kernel
def key1014 : Flags.Key := .square 2 0 1000 [-36,29,181,29,128,5,-120,181,-120,-644,106,-112,-13,-112,223,422,-316,-13,-316,82]
theorem row1014_agrees : matchesRow row1014 key1014 = true := by decide +kernel
def key1015 : Flags.Key := .square 2 1 1000 [292,-107,177,-107,-210,437,-194,177,-194,224,89,-33,-115,-33,183,-523,249,-115,249,-31]
theorem row1015_agrees : matchesRow row1015 key1015 = true := by decide +kernel
def key1016 : Flags.Key := .square 2 1 1000 [-404,7,47,7,325,-67,130,47,130,373,-102,381,-22,381,-51,386,-130,-22,-130,-249]
theorem row1016_agrees : matchesRow row1016 key1016 = true := by decide +kernel
def key1017 : Flags.Key := .hereditary (.pattern 4 3 32469) 10
theorem row1017_agrees : matchesRow row1017 key1017 = true := by decide +kernel
def key1018 : Flags.Key := .hereditary (.pattern 4 3 32623) 12
theorem row1018_agrees : matchesRow row1018 key1018 = true := by decide +kernel
def key1019 : Flags.Key := .square 2 1 1000 [208,4,87,4,-159,129,-239,87,-239,345,507,-81,-139,-81,-258,-385,266,-139,266,-28]
theorem row1019_agrees : matchesRow row1019 key1019 = true := by decide +kernel
def key1020 : Flags.Key := .hereditary (.pattern 4 11 33147) 8
theorem row1020_agrees : matchesRow row1020 key1020 = true := by decide +kernel
def key1021 : Flags.Key := .hereditary (.pattern 4 13 29347) 8
theorem row1021_agrees : matchesRow row1021 key1021 = true := by decide +kernel
def key1022 : Flags.Key := .hereditary (.pattern 4 15 54975) 12
theorem row1022_agrees : matchesRow row1022 key1022 = true := by decide +kernel
def key1023 : Flags.Key := .hereditary (.pattern 4 31 61719) 10
theorem row1023_agrees : matchesRow row1023 key1023 = true := by decide +kernel
end Reed.Bitmap
