import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key896 : Flags.Key := .hereditary (.pattern 4 12 59567) 8
theorem row896_agrees : matchesRow row896 key896 = true := by decide +kernel
def key897 : Flags.Key := .hereditary (.pattern 4 13 47087) 12
theorem row897_agrees : matchesRow row897 key897 = true := by decide +kernel
def key898 : Flags.Key := .hereditary (.pattern 4 15 10607) 6
theorem row898_agrees : matchesRow row898 key898 = true := by decide +kernel
def key899 : Flags.Key := .square 4 12 100 [0,34,-34,0,-34,0,-52,0,34,52,0,0,0,0,0,0]
theorem row899_agrees : matchesRow row899 key899 = true := by decide +kernel
def key900 : Flags.Key := .square 2 1 1000 [0,56,89,-56,0,0,292,-89,-292,0,0,502,-367,-502,0,0,131,367,-131,0]
theorem row900_agrees : matchesRow row900 key900 = true := by decide +kernel
def key901 : Flags.Key := .square 4 30 1000 [0,9,9,-696,-9,0,0,86,-9,0,0,86,696,-86,-86,0]
theorem row901_agrees : matchesRow row901 key901 = true := by decide +kernel
def key902 : Flags.Key := .square 4 3 1000 [-365,22,-111,354,-111,354,574,222,-30,133,-54,68,-54,68,305,-293]
theorem row902_agrees : matchesRow row902 key902 = true := by decide +kernel
def key903 : Flags.Key := .hereditary (.pattern 4 15 55199) 12
theorem row903_agrees : matchesRow row903 key903 = true := by decide +kernel
def key904 : Flags.Key := .square 2 0 1000 [-126,85,-245,85,22,-229,166,-245,166,195,358,168,-78,168,12,-620,195,-78,195,-218]
theorem row904_agrees : matchesRow row904 key904 = true := by decide +kernel
def key905 : Flags.Key := .square 2 1 1000 [0,164,-97,-164,0,0,571,97,-571,0,0,332,-118,-332,0,0,118,118,-118,0]
theorem row905_agrees : matchesRow row905 key905 = true := by decide +kernel
def key906 : Flags.Key := .square 2 1 1000 [0,-335,-18,335,0,0,-23,18,23,0,0,-40,605,40,0,0,141,-605,-141,0]
theorem row906_agrees : matchesRow row906 key906 = true := by decide +kernel
def key907 : Flags.Key := .square 2 1 1000 [-368,5,101,5,351,-117,109,101,109,-50,-343,351,150,351,328,129,-184,150,-184,-281]
theorem row907_agrees : matchesRow row907 key907 = true := by decide +kernel
def key908 : Flags.Key := .square 4 1 1000 [0,0,0,0,-658,132,132,181,658,-132,-132,-181,0,0,0,0]
theorem row908_agrees : matchesRow row908 key908 = true := by decide +kernel
def key909 : Flags.Key := .square 4 1 1000 [428,-327,-327,-426,-312,-107,-107,-194,-312,-107,-107,-194,-143,-196,-196,-88]
theorem row909_agrees : matchesRow row909 key909 = true := by decide +kernel
def key910 : Flags.Key := .square 0 0 1000 [486,-792,255,267]
theorem row910_agrees : matchesRow row910 key910 = true := by decide +kernel
def key911 : Flags.Key := .hereditary (.pattern 4 11 42061) 6
theorem row911_agrees : matchesRow row911 key911 = true := by decide +kernel
def key912 : Flags.Key := .square 2 0 1000 [14,28,-374,28,-195,-17,357,-374,357,2,-43,96,-24,96,149,-548,177,-24,177,135]
theorem row912_agrees : matchesRow row912 key912 = true := by decide +kernel
def key913 : Flags.Key := .square 2 1 1000 [20,-38,-23,-38,5,354,-13,-23,-13,543,365,262,-12,262,-347,-404,56,-12,56,-115]
theorem row913_agrees : matchesRow row913 key913 = true := by decide +kernel
def key914 : Flags.Key := .square 2 0 1000 [225,-99,-3,-99,-186,392,174,-3,174,-285,-657,-128,31,-128,66,177,-104,31,-104,275]
theorem row914_agrees : matchesRow row914 key914 = true := by decide +kernel
def key915 : Flags.Key := .hereditary (.pattern 4 3 57215) 12
theorem row915_agrees : matchesRow row915 key915 = true := by decide +kernel
def key916 : Flags.Key := .square 2 1 1000 [-173,-106,94,-106,261,197,113,94,113,510,-65,293,-161,293,-206,268,47,-161,47,-436]
theorem row916_agrees : matchesRow row916 key916 = true := by decide +kernel
def key917 : Flags.Key := .hereditary (.pattern 4 31 30959) 10
theorem row917_agrees : matchesRow row917 key917 = true := by decide +kernel
def key918 : Flags.Key := .hereditary (.pattern 4 31 30073) 6
theorem row918_agrees : matchesRow row918 key918 = true := by decide +kernel
def key919 : Flags.Key := .square 2 1 1000 [-385,-107,155,-107,396,109,83,155,83,229,137,236,77,236,-108,528,12,77,12,-337]
theorem row919_agrees : matchesRow row919 key919 = true := by decide +kernel
def key920 : Flags.Key := .square 2 0 1000 [231,-122,45,-122,-217,197,33,45,33,-269,-672,-63,13,-63,-72,352,285,13,285,19]
theorem row920_agrees : matchesRow row920 key920 = true := by decide +kernel
def key921 : Flags.Key := .square 0 0 1000 [-517,781,-89,-339]
theorem row921_agrees : matchesRow row921 key921 = true := by decide +kernel
def key922 : Flags.Key := .hereditary (.pattern 4 3 7999) 10
theorem row922_agrees : matchesRow row922 key922 = true := by decide +kernel
def key923 : Flags.Key := .hereditary (.pattern 4 31 28575) 10
theorem row923_agrees : matchesRow row923 key923 = true := by decide +kernel
def key924 : Flags.Key := .hereditary (.pattern 4 63 27583) 8
theorem row924_agrees : matchesRow row924 key924 = true := by decide +kernel
def key925 : Flags.Key := .hereditary (.pattern 4 13 59071) 12
theorem row925_agrees : matchesRow row925 key925 = true := by decide +kernel
def key926 : Flags.Key := .square 2 1 1000 [364,16,151,16,-296,-142,-185,151,-185,145,93,6,-148,6,-265,-660,129,-148,129,182]
theorem row926_agrees : matchesRow row926 key926 = true := by decide +kernel
def key927 : Flags.Key := .hereditary (.pattern 4 30 40959) 14
theorem row927_agrees : matchesRow row927 key927 = true := by decide +kernel
def key928 : Flags.Key := .hereditary (.pattern 4 7 38523) 10
theorem row928_agrees : matchesRow row928 key928 = true := by decide +kernel
def key929 : Flags.Key := .square 2 1 1000 [-488,35,58,35,423,-164,167,58,167,300,-86,209,132,209,-77,341,-18,132,-18,-385]
theorem row929_agrees : matchesRow row929 key929 = true := by decide +kernel
def key930 : Flags.Key := .hereditary (.pattern 4 11 33661) 8
theorem row930_agrees : matchesRow row930 key930 = true := by decide +kernel
def key931 : Flags.Key := .hereditary (.pattern 4 31 15347) 10
theorem row931_agrees : matchesRow row931 key931 = true := by decide +kernel
def key932 : Flags.Key := .hereditary (.pattern 4 15 16323) 10
theorem row932_agrees : matchesRow row932 key932 = true := by decide +kernel
def key933 : Flags.Key := .hereditary (.pattern 4 3 40751) 10
theorem row933_agrees : matchesRow row933 key933 = true := by decide +kernel
def key934 : Flags.Key := .hereditary (.pattern 4 15 16343) 12
theorem row934_agrees : matchesRow row934 key934 = true := by decide +kernel
def key935 : Flags.Key := .hereditary (.pattern 4 13 24413) 10
theorem row935_agrees : matchesRow row935 key935 = true := by decide +kernel
def key936 : Flags.Key := .hereditary (.pattern 4 13 30687) 12
theorem row936_agrees : matchesRow row936 key936 = true := by decide +kernel
def key937 : Flags.Key := .hereditary (.pattern 4 15 19327) 8
theorem row937_agrees : matchesRow row937 key937 = true := by decide +kernel
def key938 : Flags.Key := .hereditary (.pattern 4 31 8315) 4
theorem row938_agrees : matchesRow row938 key938 = true := by decide +kernel
def key939 : Flags.Key := .hereditary (.pattern 4 3 64123) 12
theorem row939_agrees : matchesRow row939 key939 = true := by decide +kernel
def key940 : Flags.Key := .hereditary (.pattern 4 12 8177) 10
theorem row940_agrees : matchesRow row940 key940 = true := by decide +kernel
def key941 : Flags.Key := .hereditary (.pattern 4 12 46079) 12
theorem row941_agrees : matchesRow row941 key941 = true := by decide +kernel
def key942 : Flags.Key := .hereditary (.pattern 4 15 3071) 10
theorem row942_agrees : matchesRow row942 key942 = true := by decide +kernel
def key943 : Flags.Key := .square 2 0 1000 [147,-66,121,-66,-192,238,174,121,174,-94,-433,-98,-1,-98,-152,631,-171,-1,-171,300]
theorem row943_agrees : matchesRow row943 key943 = true := by decide +kernel
def key944 : Flags.Key := .hereditary (.pattern 4 15 57215) 12
theorem row944_agrees : matchesRow row944 key944 = true := by decide +kernel
def key945 : Flags.Key := .hereditary (.pattern 4 15 55133) 10
theorem row945_agrees : matchesRow row945 key945 = true := by decide +kernel
def key946 : Flags.Key := .hereditary (.pattern 4 31 15867) 10
theorem row946_agrees : matchesRow row946 key946 = true := by decide +kernel
def key947 : Flags.Key := .hereditary (.pattern 4 11 35711) 10
theorem row947_agrees : matchesRow row947 key947 = true := by decide +kernel
def key948 : Flags.Key := .hereditary (.pattern 4 31 2191) 6
theorem row948_agrees : matchesRow row948 key948 = true := by decide +kernel
def key949 : Flags.Key := .hereditary (.pattern 4 3 11819) 8
theorem row949_agrees : matchesRow row949 key949 = true := by decide +kernel
def key950 : Flags.Key := .hereditary (.pattern 4 31 827) 4
theorem row950_agrees : matchesRow row950 key950 = true := by decide +kernel
def key951 : Flags.Key := .hereditary (.pattern 4 7 38783) 12
theorem row951_agrees : matchesRow row951 key951 = true := by decide +kernel
def key952 : Flags.Key := .hereditary (.pattern 4 31 62303) 10
theorem row952_agrees : matchesRow row952 key952 = true := by decide +kernel
def key953 : Flags.Key := .hereditary (.pattern 4 12 4089) 10
theorem row953_agrees : matchesRow row953 key953 = true := by decide +kernel
def key954 : Flags.Key := .hereditary (.pattern 4 11 36735) 10
theorem row954_agrees : matchesRow row954 key954 = true := by decide +kernel
def key955 : Flags.Key := .square 2 1 100 [0,6,-20,-6,0,0,57,20,-57,0,0,-30,5,30,0,0,19,-5,-19,0]
theorem row955_agrees : matchesRow row955 key955 = true := by decide +kernel
def key956 : Flags.Key := .square 4 30 1000 [0,22,22,-706,-22,0,0,-13,-22,0,0,-13,706,13,13,0]
theorem row956_agrees : matchesRow row956 key956 = true := by decide +kernel
def key957 : Flags.Key := .square 4 3 1000 [405,-26,83,-273,83,-273,-748,-223,-88,57,55,2,55,2,9,-217]
theorem row957_agrees : matchesRow row957 key957 = true := by decide +kernel
def key958 : Flags.Key := .square 2 1 1000 [0,456,-119,-456,0,0,-31,119,31,0,0,174,-474,-174,0,0,-147,474,147,0]
theorem row958_agrees : matchesRow row958 key958 = true := by decide +kernel
def key959 : Flags.Key := .square 4 7 1000 [47,102,-266,-53,-266,-53,381,117,-266,-53,381,117,381,117,-539,-12]
theorem row959_agrees : matchesRow row959 key959 = true := by decide +kernel
end Reed.Bitmap
