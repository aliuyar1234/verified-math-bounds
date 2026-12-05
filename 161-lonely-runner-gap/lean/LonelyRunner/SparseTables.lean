import LonelyRunner.KnotTable

namespace LonelyRunner

def baselineTable : RadiusTable :=
  ⟨10000000, 221, 107, [
    ⟨76457, 221, 130⟩,
    ⟨70918, 221, 135⟩,
    ⟨69883, 221, 136⟩,
    ⟨68870, 221, 137⟩,
    ⟨66910, 221, 139⟩,
    ⟨65960, 221, 140⟩,
    ⟨65031, 221, 141⟩,
    ⟨64122, 221, 142⟩,
    ⟨63231, 221, 143⟩,
    ⟨62359, 221, 144⟩,
    ⟨60668, 221, 146⟩,
    ⟨59848, 221, 147⟩,
    ⟨552104, 221, 150⟩,
    ⟨1052945, 221, 152⟩,
    ⟨1881908, 221, 153⟩,
    ⟨504161, 221, 154⟩,
    ⟨266504, 221, 155⟩,
    ⟨71488, 221, 160⟩,
    ⟨68856, 221, 163⟩,
    ⟨74959, 222, 131⟩,
    ⟨73832, 222, 132⟩,
    ⟨61228, 222, 145⟩,
    ⟨50139, 222, 149⟩,
    ⟨687182, 222, 151⟩,
    ⟨1139359, 222, 158⟩,
    ⟨830616, 223, 154⟩,
    ⟨26415, 224, 128⟩,
    ⟨72081, 224, 133⟩,
    ⟨71013, 224, 134⟩,
    ⟨66970, 224, 138⟩,
    ⟨66040, 224, 148⟩,
    ⟨337827, 224, 151⟩,
    ⟨1140804, 224, 152⟩,
    ⟨109312, 224, 157⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem baselineClose_checked :
    baselineTable.checkBand 6084543 5000000 0 1 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_128 :
    baselineTable.checkRow 2097993 5000000 31 1 143 128 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_130 :
    baselineTable.checkRow 2097993 5000000 31 1 143 130 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_131 :
    baselineTable.checkRow 2097993 5000000 31 1 143 131 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_132 :
    baselineTable.checkRow 2097993 5000000 31 1 143 132 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_133 :
    baselineTable.checkRow 2097993 5000000 31 1 143 133 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_134 :
    baselineTable.checkRow 2097993 5000000 31 1 143 134 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_135 :
    baselineTable.checkRow 2097993 5000000 31 1 143 135 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_136 :
    baselineTable.checkRow 2097993 5000000 31 1 143 136 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_137 :
    baselineTable.checkRow 2097993 5000000 31 1 143 137 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_138 :
    baselineTable.checkRow 2097993 5000000 31 1 143 138 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_139 :
    baselineTable.checkRow 2097993 5000000 31 1 143 139 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_140 :
    baselineTable.checkRow 2097993 5000000 31 1 143 140 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_141 :
    baselineTable.checkRow 2097993 5000000 31 1 143 141 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_142 :
    baselineTable.checkRow 2097993 5000000 31 1 143 142 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_143 :
    baselineTable.checkRow 2097993 5000000 31 1 143 143 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_144 :
    baselineTable.checkRow 2097993 5000000 31 1 143 144 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_145 :
    baselineTable.checkRow 2097993 5000000 31 1 143 145 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_146 :
    baselineTable.checkRow 2097993 5000000 31 1 143 146 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_147 :
    baselineTable.checkRow 2097993 5000000 31 1 143 147 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_148 :
    baselineTable.checkRow 2097993 5000000 31 1 143 148 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_149 :
    baselineTable.checkRow 2097993 5000000 31 1 143 149 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_150 :
    baselineTable.checkRow 2097993 5000000 31 1 143 150 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_151 :
    baselineTable.checkRow 2097993 5000000 31 1 143 151 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_152 :
    baselineTable.checkRow 2097993 5000000 31 1 143 152 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_153 :
    baselineTable.checkRow 2097993 5000000 31 1 143 153 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_154 :
    baselineTable.checkRow 2097993 5000000 31 1 143 154 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_155 :
    baselineTable.checkRow 2097993 5000000 31 1 143 155 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_157 :
    baselineTable.checkRow 2097993 5000000 31 1 143 157 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_158 :
    baselineTable.checkRow 2097993 5000000 31 1 143 158 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_160 :
    baselineTable.checkRow 2097993 5000000 31 1 143 160 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem baselineFar_at_163 :
    baselineTable.checkRow 2097993 5000000 31 1 143 163 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem baselineFar_checked :
    baselineTable.checkBand 2097993 5000000 31 1 143 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · change [130, 135, 136, 137, 139, 140, 141, 142, 143, 144, 146, 147, 150, 152, 153, 154, 155, 160, 163, 131, 132, 145, 149, 151, 158, 154, 128, 133, 134, 138, 148, 151, 152, 157].all (baselineTable.checkRow 2097993 5000000 31 1 143) = true
    simp only [List.all_cons,List.all_nil,Bool.true_and,baselineFar_at_128,
      baselineFar_at_130,
      baselineFar_at_131,
      baselineFar_at_132,
      baselineFar_at_133,
      baselineFar_at_134,
      baselineFar_at_135,
      baselineFar_at_136,
      baselineFar_at_137,
      baselineFar_at_138,
      baselineFar_at_139,
      baselineFar_at_140,
      baselineFar_at_141,
      baselineFar_at_142,
      baselineFar_at_143,
      baselineFar_at_144,
      baselineFar_at_145,
      baselineFar_at_146,
      baselineFar_at_147,
      baselineFar_at_148,
      baselineFar_at_149,
      baselineFar_at_150,
      baselineFar_at_151,
      baselineFar_at_152,
      baselineFar_at_153,
      baselineFar_at_154,
      baselineFar_at_155,
      baselineFar_at_157,
      baselineFar_at_158,
      baselineFar_at_160,
      baselineFar_at_163]

def enlargedTable : RadiusTable :=
  ⟨10000000, 313, 157, [
    ⟨62426, 313, 160⟩,
    ⟨104494, 313, 161⟩,
    ⟨67175, 313, 162⟩,
    ⟨11039, 313, 163⟩,
    ⟨59427, 313, 164⟩,
    ⟨56639, 313, 168⟩,
    ⟨29479, 313, 174⟩,
    ⟨103831, 313, 175⟩,
    ⟨151420, 313, 177⟩,
    ⟨49358, 313, 180⟩,
    ⟨221034, 313, 181⟩,
    ⟨385490, 313, 184⟩,
    ⟨712402, 313, 187⟩,
    ⟨683412, 313, 188⟩,
    ⟨512763, 313, 191⟩,
    ⟨161277, 313, 194⟩,
    ⟨684841, 313, 196⟩,
    ⟨5793, 313, 197⟩,
    ⟨162249, 314, 165⟩,
    ⟨743, 314, 166⟩,
    ⟨110936, 314, 169⟩,
    ⟨53870, 314, 172⟩,
    ⟨693059, 314, 185⟩,
    ⟨523199, 314, 189⟩,
    ⟨326299, 315, 186⟩,
    ⟨1297326, 315, 190⟩,
    ⟨14931, 315, 202⟩,
    ⟨10423, 316, 167⟩,
    ⟨257975, 316, 189⟩,
    ⟨787921, 316, 192⟩,
    ⟨15498, 316, 198⟩,
    ⟨53985, 317, 171⟩,
    ⟨75784, 317, 173⟩,
    ⟨246342, 317, 186⟩,
    ⟨63983, 317, 189⟩,
    ⟨158148, 317, 193⟩,
    ⟨40042, 317, 195⟩,
    ⟨222489, 318, 189⟩,
    ⟨822498, 318, 191⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem enlargedClose_checked :
    enlargedTable.checkBand 5121397 5000000 0 1 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_160 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 160 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_161 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 161 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_162 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 162 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_163 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 163 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_164 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 164 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_165 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 165 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_166 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 166 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_167 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 167 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_168 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 168 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_169 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 169 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_171 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 171 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_172 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 172 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_173 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 173 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_174 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 174 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_175 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 175 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_177 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 177 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_180 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 180 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_181 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 181 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_184 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 184 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_185 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 185 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_186 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 186 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_187 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_188 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 188 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_189 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 189 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_190 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 190 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_191 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 191 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_192 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 192 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_193 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 193 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_194 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 194 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_195 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 195 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_196 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 196 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_197 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 197 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_198 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 198 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem enlargedFar_at_202 :
    enlargedTable.checkRow 2991 15625 7319607 200000 224 202 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem enlargedFar_checked :
    enlargedTable.checkBand 2991 15625 7319607 200000 224 = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · change [160, 161, 162, 163, 164, 168, 174, 175, 177, 180, 181, 184, 187, 188, 191, 194, 196, 197, 165, 166, 169, 172, 185, 189, 186, 190, 202, 167, 189, 192, 198, 171, 173, 186, 189, 193, 195, 189, 191].all (enlargedTable.checkRow 2991 15625 7319607 200000 224) = true
    simp only [List.all_cons,List.all_nil,Bool.true_and,enlargedFar_at_160,
      enlargedFar_at_161,
      enlargedFar_at_162,
      enlargedFar_at_163,
      enlargedFar_at_164,
      enlargedFar_at_165,
      enlargedFar_at_166,
      enlargedFar_at_167,
      enlargedFar_at_168,
      enlargedFar_at_169,
      enlargedFar_at_171,
      enlargedFar_at_172,
      enlargedFar_at_173,
      enlargedFar_at_174,
      enlargedFar_at_175,
      enlargedFar_at_177,
      enlargedFar_at_180,
      enlargedFar_at_181,
      enlargedFar_at_184,
      enlargedFar_at_185,
      enlargedFar_at_186,
      enlargedFar_at_187,
      enlargedFar_at_188,
      enlargedFar_at_189,
      enlargedFar_at_190,
      enlargedFar_at_191,
      enlargedFar_at_192,
      enlargedFar_at_193,
      enlargedFar_at_194,
      enlargedFar_at_195,
      enlargedFar_at_196,
      enlargedFar_at_197,
      enlargedFar_at_198,
      enlargedFar_at_202]
end LonelyRunner
