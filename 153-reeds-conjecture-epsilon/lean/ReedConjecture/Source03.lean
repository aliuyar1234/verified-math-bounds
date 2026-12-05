import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key192 : Flags.Key := .hereditary (.pattern 4 1 49151) 14
theorem row192_agrees : matchesRow row192 key192 = true := by decide +kernel
def key193 : Flags.Key := .hereditary (.pattern 4 15 40959) 14
theorem row193_agrees : matchesRow row193 key193 = true := by decide +kernel
def key194 : Flags.Key := .hereditary (.pattern 4 7 34623) 10
theorem row194_agrees : matchesRow row194 key194 = true := by decide +kernel
def key195 : Flags.Key := .hereditary (.pattern 4 12 59839) 10
theorem row195_agrees : matchesRow row195 key195 = true := by decide +kernel
def key196 : Flags.Key := .hereditary (.pattern 4 30 3839) 10
theorem row196_agrees : matchesRow row196 key196 = true := by decide +kernel
def key197 : Flags.Key := .hereditary (.pattern 4 1 65535) 14
theorem row197_agrees : matchesRow row197 key197 = true := by decide +kernel
def key198 : Flags.Key := .square 2 0 1000 [-242,113,134,113,178,-280,173,134,173,-113,736,-39,25,-39,93,15,-263,25,-263,-69]
theorem row198_agrees : matchesRow row198 key198 = true := by decide +kernel
def key199 : Flags.Key := .hereditary (.pattern 4 3 54741) 10
theorem row199_agrees : matchesRow row199 key199 = true := by decide +kernel
def key200 : Flags.Key := .hereditary (.pattern 4 12 57237) 10
theorem row200_agrees : matchesRow row200 key200 = true := by decide +kernel
def key201 : Flags.Key := .hereditary (.pattern 4 12 60911) 12
theorem row201_agrees : matchesRow row201 key201 = true := by decide +kernel
def key202 : Flags.Key := .square 0 0 1000 [-552,805,-54,-210]
theorem row202_agrees : matchesRow row202 key202 = true := by decide +kernel
def key203 : Flags.Key := .square 2 0 1000 [137,-48,201,-48,-62,95,-324,201,-324,-11,-418,-115,-66,-115,-168,647,46,-66,46,108]
theorem row203_agrees : matchesRow row203 key203 = true := by decide +kernel
def key204 : Flags.Key := .hereditary (.pattern 4 13 29619) 10
theorem row204_agrees : matchesRow row204 key204 = true := by decide +kernel
def key205 : Flags.Key := .hereditary (.pattern 4 13 32069) 8
theorem row205_agrees : matchesRow row205 key205 = true := by decide +kernel
def key206 : Flags.Key := .hereditary (.pattern 4 12 36863) 12
theorem row206_agrees : matchesRow row206 key206 = true := by decide +kernel
def key207 : Flags.Key := .hereditary (.pattern 4 15 38847) 12
theorem row207_agrees : matchesRow row207 key207 = true := by decide +kernel
def key208 : Flags.Key := .hereditary (.pattern 4 13 30447) 12
theorem row208_agrees : matchesRow row208 key208 = true := by decide +kernel
def key209 : Flags.Key := .hereditary (.pattern 4 15 55231) 14
theorem row209_agrees : matchesRow row209 key209 = true := by decide +kernel
def key210 : Flags.Key := .hereditary (.pattern 4 11 15831) 12
theorem row210_agrees : matchesRow row210 key210 = true := by decide +kernel
def key211 : Flags.Key := .hereditary (.pattern 4 7 57343) 14
theorem row211_agrees : matchesRow row211 key211 = true := by decide +kernel
def key212 : Flags.Key := .hereditary (.pattern 4 11 44667) 8
theorem row212_agrees : matchesRow row212 key212 = true := by decide +kernel
def key213 : Flags.Key := .hereditary (.pattern 4 3 11071) 10
theorem row213_agrees : matchesRow row213 key213 = true := by decide +kernel
def key214 : Flags.Key := .hereditary (.pattern 4 15 16383) 12
theorem row214_agrees : matchesRow row214 key214 = true := by decide +kernel
def key215 : Flags.Key := .hereditary (.pattern 4 31 31675) 10
theorem row215_agrees : matchesRow row215 key215 = true := by decide +kernel
def key216 : Flags.Key := .hereditary (.pattern 4 11 33135) 8
theorem row216_agrees : matchesRow row216 key216 = true := by decide +kernel
def key217 : Flags.Key := .hereditary (.pattern 4 3 57199) 12
theorem row217_agrees : matchesRow row217 key217 = true := by decide +kernel
def key218 : Flags.Key := .hereditary (.pattern 4 7 34687) 10
theorem row218_agrees : matchesRow row218 key218 = true := by decide +kernel
def key219 : Flags.Key := .hereditary (.pattern 4 30 34415) 8
theorem row219_agrees : matchesRow row219 key219 = true := by decide +kernel
def key220 : Flags.Key := .hereditary (.pattern 4 63 27391) 8
theorem row220_agrees : matchesRow row220 key220 = true := by decide +kernel
def key221 : Flags.Key := .hereditary (.pattern 4 30 15829) 10
theorem row221_agrees : matchesRow row221 key221 = true := by decide +kernel
def key222 : Flags.Key := .hereditary (.pattern 4 3 44759) 10
theorem row222_agrees : matchesRow row222 key222 = true := by decide +kernel
def key223 : Flags.Key := .hereditary (.pattern 4 15 64861) 10
theorem row223_agrees : matchesRow row223 key223 = true := by decide +kernel
def key224 : Flags.Key := .hereditary (.pattern 4 13 13299) 10
theorem row224_agrees : matchesRow row224 key224 = true := by decide +kernel
def key225 : Flags.Key := .hereditary (.pattern 4 13 59263) 12
theorem row225_agrees : matchesRow row225 key225 = true := by decide +kernel
def key226 : Flags.Key := .hereditary (.pattern 4 31 16371) 10
theorem row226_agrees : matchesRow row226 key226 = true := by decide +kernel
def key227 : Flags.Key := .hereditary (.pattern 4 3 61311) 12
theorem row227_agrees : matchesRow row227 key227 = true := by decide +kernel
def key228 : Flags.Key := .hereditary (.pattern 4 30 11519) 10
theorem row228_agrees : matchesRow row228 key228 = true := by decide +kernel
def key229 : Flags.Key := .hereditary (.pattern 4 3 49047) 10
theorem row229_agrees : matchesRow row229 key229 = true := by decide +kernel
def key230 : Flags.Key := .hereditary (.pattern 4 15 24243) 10
theorem row230_agrees : matchesRow row230 key230 = true := by decide +kernel
def key231 : Flags.Key := .hereditary (.pattern 4 13 37759) 10
theorem row231_agrees : matchesRow row231 key231 = true := by decide +kernel
def key232 : Flags.Key := .hereditary (.pattern 4 31 31135) 10
theorem row232_agrees : matchesRow row232 key232 = true := by decide +kernel
def key233 : Flags.Key := .hereditary (.pattern 4 13 26367) 12
theorem row233_agrees : matchesRow row233 key233 = true := by decide +kernel
def key234 : Flags.Key := .hereditary (.pattern 4 31 3983) 8
theorem row234_agrees : matchesRow row234 key234 = true := by decide +kernel
def key235 : Flags.Key := .hereditary (.pattern 4 13 63231) 14
theorem row235_agrees : matchesRow row235 key235 = true := by decide +kernel
def key236 : Flags.Key := .hereditary (.pattern 4 3 45015) 10
theorem row236_agrees : matchesRow row236 key236 = true := by decide +kernel
def key237 : Flags.Key := .hereditary (.pattern 4 13 2015) 10
theorem row237_agrees : matchesRow row237 key237 = true := by decide +kernel
def key238 : Flags.Key := .hereditary (.pattern 4 15 15347) 10
theorem row238_agrees : matchesRow row238 key238 = true := by decide +kernel
def key239 : Flags.Key := .hereditary (.pattern 4 3 49023) 12
theorem row239_agrees : matchesRow row239 key239 = true := by decide +kernel
def key240 : Flags.Key := .hereditary (.pattern 4 15 38879) 12
theorem row240_agrees : matchesRow row240 key240 = true := by decide +kernel
def key241 : Flags.Key := .hereditary (.pattern 4 13 43007) 12
theorem row241_agrees : matchesRow row241 key241 = true := by decide +kernel
def key242 : Flags.Key := .hereditary (.pattern 4 11 8119) 12
theorem row242_agrees : matchesRow row242 key242 = true := by decide +kernel
def key243 : Flags.Key := .square 2 1 100 [0,8,0,-8,0,0,68,0,-68,0,0,0,-17,0,0,0,1,17,-1,0]
theorem row243_agrees : matchesRow row243 key243 = true := by decide +kernel
def key244 : Flags.Key := .square 4 12 100 [0,0,0,0,0,0,71,0,0,-71,0,0,0,0,0,0]
theorem row244_agrees : matchesRow row244 key244 = true := by decide +kernel
def key245 : Flags.Key := .hereditary (.degree 100 false) 6
theorem row245_agrees : matchesRow row245 key245 = true := by decide +kernel
def key246 : Flags.Key := .hereditary (.pattern 3 0 255) 14
theorem row246_agrees : matchesRow row246 key246 = true := by decide +kernel
def key247 : Flags.Key := .square 2 1 1000 [0,339,-100,-339,0,0,223,100,-223,0,0,353,-442,-353,0,0,76,442,-76,0]
theorem row247_agrees : matchesRow row247 key247 = true := by decide +kernel
def key248 : Flags.Key := .square 4 1 1000 [0,0,0,0,0,-500,500,0,0,500,-500,0,0,0,0,0]
theorem row248_agrees : matchesRow row248 key248 = true := by decide +kernel
def key249 : Flags.Key := .square 2 1 1000 [0,24,220,-24,0,0,206,-220,-206,0,0,530,-318,-530,0,0,164,318,-164,0]
theorem row249_agrees : matchesRow row249 key249 = true := by decide +kernel
def key250 : Flags.Key := .square 2 0 1000 [0,-56,518,56,0,0,449,-518,-449,0,0,-99,10,99,0,0,127,-10,-127,0]
theorem row250_agrees : matchesRow row250 key250 = true := by decide +kernel
def key251 : Flags.Key := .square 4 3 1000 [-365,-2,-29,347,-29,347,569,147,-202,91,-208,156,-208,156,305,49]
theorem row251_agrees : matchesRow row251 key251 = true := by decide +kernel
def key252 : Flags.Key := .square 4 30 1000 [0,176,176,-658,-176,0,0,-50,-176,0,0,-50,658,50,50,0]
theorem row252_agrees : matchesRow row252 key252 = true := by decide +kernel
def key253 : Flags.Key := .hereditary (.pattern 4 3 60287) 12
theorem row253_agrees : matchesRow row253 key253 = true := by decide +kernel
def key254 : Flags.Key := .square 4 3 1000 [18,-507,-104,91,-104,91,552,-115,-435,86,-38,-95,-38,-95,278,-304]
theorem row254_agrees : matchesRow row254 key254 = true := by decide +kernel
def key255 : Flags.Key := .hereditary (.pattern 4 7 15831) 10
theorem row255_agrees : matchesRow row255 key255 = true := by decide +kernel
end Reed.Bitmap
