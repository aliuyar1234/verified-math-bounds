import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key128 : Flags.Key := .hereditary (.pattern 4 7 48599) 10
theorem row128_agrees : matchesRow row128 key128 = true := by decide +kernel
def key129 : Flags.Key := .hereditary (.pattern 4 1 63487) 14
theorem row129_agrees : matchesRow row129 key129 = true := by decide +kernel
def key130 : Flags.Key := .square 4 3 1000 [437,-41,-19,-431,-19,-431,-491,-330,122,-111,33,-99,33,-99,-184,-33]
theorem row130_agrees : matchesRow row130 key130 = true := by decide +kernel
def key131 : Flags.Key := .square 2 1 1000 [-60,2,25,2,27,-124,58,25,58,-801,-307,-9,226,-9,350,38,-43,226,-43,81]
theorem row131_agrees : matchesRow row131 key131 = true := by decide +kernel
def key132 : Flags.Key := .hereditary (.pattern 4 30 32767) 14
theorem row132_agrees : matchesRow row132 key132 = true := by decide +kernel
def key133 : Flags.Key := .hereditary (.pattern 4 31 62295) 10
theorem row133_agrees : matchesRow row133 key133 = true := by decide +kernel
def key134 : Flags.Key := .split (.pattern 4 63 59520) 35 false true true
theorem row134_agrees : matchesRow row134 key134 = true := by decide +kernel
def key135 : Flags.Key := .square 4 12 1000 [0,-427,427,0,427,0,-366,-29,-427,366,0,29,0,29,-29,0]
theorem row135_agrees : matchesRow row135 key135 = true := by decide +kernel
def key136 : Flags.Key := .square 2 0 1000 [56,-105,3,-105,65,-230,-167,3,-167,203,-173,147,122,147,-156,-242,469,122,469,-440]
theorem row136_agrees : matchesRow row136 key136 = true := by decide +kernel
def key137 : Flags.Key := .hereditary (.pattern 4 15 55295) 14
theorem row137_agrees : matchesRow row137 key137 = true := by decide +kernel
def key138 : Flags.Key := .square 2 1 1000 [362,86,-4,86,-335,-88,-107,-4,-107,-266,-40,-341,-121,-341,189,-494,-100,-121,-100,277]
theorem row138_agrees : matchesRow row138 key138 = true := by decide +kernel
def key139 : Flags.Key := .hereditary (.pattern 4 12 65535) 14
theorem row139_agrees : matchesRow row139 key139 = true := by decide +kernel
def key140 : Flags.Key := .hereditary (.pattern 4 7 32767) 14
theorem row140_agrees : matchesRow row140 key140 = true := by decide +kernel
def key141 : Flags.Key := .hereditary (.pattern 4 13 29307) 10
theorem row141_agrees : matchesRow row141 key141 = true := by decide +kernel
def key142 : Flags.Key := .hereditary (.pattern 4 1 32767) 14
theorem row142_agrees : matchesRow row142 key142 = true := by decide +kernel
def key143 : Flags.Key := .square 2 1 1000 [-270,-51,37,-51,232,-131,4,37,4,140,-423,213,-75,213,287,561,209,-75,209,-251]
theorem row143_agrees : matchesRow row143 key143 = true := by decide +kernel
def key144 : Flags.Key := .hereditary (.pattern 4 15 32661) 10
theorem row144_agrees : matchesRow row144 key144 = true := by decide +kernel
def key145 : Flags.Key := .hereditary (.pattern 4 0 65535) 14
theorem row145_agrees : matchesRow row145 key145 = true := by decide +kernel
def key146 : Flags.Key := .square 2 0 1000 [-211,119,83,119,133,-295,90,83,90,292,652,-42,-23,-42,-46,-517,37,-23,37,-83]
theorem row146_agrees : matchesRow row146 key146 = true := by decide +kernel
def key147 : Flags.Key := .square 2 1 1000 [-443,62,20,62,384,-310,-36,20,-36,-64,-156,245,14,245,419,353,-25,14,-25,-313]
theorem row147_agrees : matchesRow row147 key147 = true := by decide +kernel
def key148 : Flags.Key := .hereditary (.pattern 4 11 37231) 8
theorem row148_agrees : matchesRow row148 key148 = true := by decide +kernel
def key149 : Flags.Key := .hereditary (.pattern 4 31 15615) 10
theorem row149_agrees : matchesRow row149 key149 = true := by decide +kernel
def key150 : Flags.Key := .hereditary (.pattern 4 13 34687) 10
theorem row150_agrees : matchesRow row150 key150 = true := by decide +kernel
def key151 : Flags.Key := .hereditary (.pattern 4 3 65237) 10
theorem row151_agrees : matchesRow row151 key151 = true := by decide +kernel
def key152 : Flags.Key := .square 2 0 1000 [-160,123,7,123,101,116,-231,7,-231,286,489,-57,-79,-57,271,-609,-3,-79,-3,-174]
theorem row152_agrees : matchesRow row152 key152 = true := by decide +kernel
def key153 : Flags.Key := .square 2 1 1000 [375,38,-47,38,-255,18,-320,-47,-320,130,-16,-192,80,-192,-247,-612,127,80,127,95]
theorem row153_agrees : matchesRow row153 key153 = true := by decide +kernel
def key154 : Flags.Key := .hereditary (.pattern 4 3 28267) 10
theorem row154_agrees : matchesRow row154 key154 = true := by decide +kernel
def key155 : Flags.Key := .hereditary (.pattern 4 15 64855) 10
theorem row155_agrees : matchesRow row155 key155 = true := by decide +kernel
def key156 : Flags.Key := .hereditary (.pattern 4 7 10711) 8
theorem row156_agrees : matchesRow row156 key156 = true := by decide +kernel
def key157 : Flags.Key := .hereditary (.pattern 4 7 7095) 10
theorem row157_agrees : matchesRow row157 key157 = true := by decide +kernel
def key158 : Flags.Key := .hereditary (.pattern 4 30 34943) 8
theorem row158_agrees : matchesRow row158 key158 = true := by decide +kernel
def key159 : Flags.Key := .hereditary (.pattern 4 11 61051) 8
theorem row159_agrees : matchesRow row159 key159 = true := by decide +kernel
def key160 : Flags.Key := .hereditary (.pattern 4 11 28203) 6
theorem row160_agrees : matchesRow row160 key160 = true := by decide +kernel
def key161 : Flags.Key := .hereditary (.pattern 4 15 32655) 12
theorem row161_agrees : matchesRow row161 key161 = true := by decide +kernel
def key162 : Flags.Key := .hereditary (.pattern 4 7 15555) 8
theorem row162_agrees : matchesRow row162 key162 = true := by decide +kernel
def key163 : Flags.Key := .hereditary (.pattern 4 3 44863) 10
theorem row163_agrees : matchesRow row163 key163 = true := by decide +kernel
def key164 : Flags.Key := .hereditary (.pattern 4 3 44927) 12
theorem row164_agrees : matchesRow row164 key164 = true := by decide +kernel
def key165 : Flags.Key := .hereditary (.pattern 4 13 29627) 10
theorem row165_agrees : matchesRow row165 key165 = true := by decide +kernel
def key166 : Flags.Key := .hereditary (.pattern 4 3 32767) 14
theorem row166_agrees : matchesRow row166 key166 = true := by decide +kernel
def key167 : Flags.Key := .hereditary (.pattern 4 7 38507) 10
theorem row167_agrees : matchesRow row167 key167 = true := by decide +kernel
def key168 : Flags.Key := .hereditary (.pattern 4 1 61439) 14
theorem row168_agrees : matchesRow row168 key168 = true := by decide +kernel
def key169 : Flags.Key := .split (.pattern 4 63 60032) 35 false true true
theorem row169_agrees : matchesRow row169 key169 = true := by decide +kernel
def key170 : Flags.Key := .hereditary (.pattern 4 15 959) 10
theorem row170_agrees : matchesRow row170 key170 = true := by decide +kernel
def key171 : Flags.Key := .hereditary (.pattern 4 13 63487) 14
theorem row171_agrees : matchesRow row171 key171 = true := by decide +kernel
def key172 : Flags.Key := .square 2 1 1000 [210,-70,4,-70,-117,521,-226,4,-226,232,166,201,-149,201,-162,-486,208,-149,208,-56]
theorem row172_agrees : matchesRow row172 key172 = true := by decide +kernel
def key173 : Flags.Key := .hereditary (.pattern 4 12 3823) 10
theorem row173_agrees : matchesRow row173 key173 = true := by decide +kernel
def key174 : Flags.Key := .hereditary (.pattern 4 15 33151) 8
theorem row174_agrees : matchesRow row174 key174 = true := by decide +kernel
def key175 : Flags.Key := .hereditary (.pattern 4 63 26775) 6
theorem row175_agrees : matchesRow row175 key175 = true := by decide +kernel
def key176 : Flags.Key := .hereditary (.pattern 4 3 5951) 10
theorem row176_agrees : matchesRow row176 key176 = true := by decide +kernel
def key177 : Flags.Key := .hereditary (.pattern 4 11 40951) 14
theorem row177_agrees : matchesRow row177 key177 = true := by decide +kernel
def key178 : Flags.Key := .hereditary (.pattern 4 63 27135) 8
theorem row178_agrees : matchesRow row178 key178 = true := by decide +kernel
def key179 : Flags.Key := .hereditary (.pattern 4 11 34719) 12
theorem row179_agrees : matchesRow row179 key179 = true := by decide +kernel
def key180 : Flags.Key := .hereditary (.pattern 4 15 51071) 10
theorem row180_agrees : matchesRow row180 key180 = true := by decide +kernel
def key181 : Flags.Key := .hereditary (.pattern 4 3 55295) 14
theorem row181_agrees : matchesRow row181 key181 = true := by decide +kernel
def key182 : Flags.Key := .hereditary (.pattern 4 11 30623) 12
theorem row182_agrees : matchesRow row182 key182 = true := by decide +kernel
def key183 : Flags.Key := .hereditary (.pattern 4 15 7095) 10
theorem row183_agrees : matchesRow row183 key183 = true := by decide +kernel
def key184 : Flags.Key := .hereditary (.pattern 4 12 40959) 12
theorem row184_agrees : matchesRow row184 key184 = true := by decide +kernel
def key185 : Flags.Key := .hereditary (.pattern 4 15 60799) 10
theorem row185_agrees : matchesRow row185 key185 = true := by decide +kernel
def key186 : Flags.Key := .hereditary (.pattern 4 3 53103) 12
theorem row186_agrees : matchesRow row186 key186 = true := by decide +kernel
def key187 : Flags.Key := .hereditary (.pattern 4 3 64725) 10
theorem row187_agrees : matchesRow row187 key187 = true := by decide +kernel
def key188 : Flags.Key := .hereditary (.pattern 4 31 62267) 10
theorem row188_agrees : matchesRow row188 key188 = true := by decide +kernel
def key189 : Flags.Key := .hereditary (.pattern 4 13 13311) 12
theorem row189_agrees : matchesRow row189 key189 = true := by decide +kernel
def key190 : Flags.Key := .hereditary (.pattern 4 31 63359) 12
theorem row190_agrees : matchesRow row190 key190 = true := by decide +kernel
def key191 : Flags.Key := .hereditary (.pattern 4 30 34559) 10
theorem row191_agrees : matchesRow row191 key191 = true := by decide +kernel
end Reed.Bitmap
