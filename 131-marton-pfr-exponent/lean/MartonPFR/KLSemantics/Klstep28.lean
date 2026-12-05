import MartonPFR.KLSemantics.Klstep28.Block0
import MartonPFR.KLSemantics.Klstep28.Block1
import MartonPFR.KLSemantics.Klstep28.Block2
import MartonPFR.KLSemantics.Klstep28.Block3
import MartonPFR.KLSemantics.Klstep28.Block4
import MartonPFR.KLSemantics.Klstep28.Block5
import MartonPFR.KLSemantics.Klstep28.Block6
import MartonPFR.KLSemantics.Klstep28.Block7
import MartonPFR.KLSemantics.Klstep28.Block8
import MartonPFR.KLSemantics.Klstep28.Block9
import MartonPFR.KLSemantics.Klstep28.Block10
import MartonPFR.KLSemantics.Klstep28.Block11
import MartonPFR.KLSemantics.Klstep28.Block12
import MartonPFR.KLSemantics.Klstep28.Block13
import MartonPFR.KLSemantics.Klstep28.Block14
import MartonPFR.KLSemantics.Klstep28.Block15
import MartonPFR.KLSemantics.Klstep28.Block16
import MartonPFR.KLSemantics.Klstep28.Block17
import MartonPFR.KLSemantics.Klstep28.Block18
import MartonPFR.KLSemantics.Klstep28.Block19
import MartonPFR.KLSemantics.Klstep28.Block20
import MartonPFR.KLSemantics.Klstep28.Block21
import MartonPFR.KLSemantics.Klstep28.Block22
import MartonPFR.KLSemantics.Klstep28.Block23
import MartonPFR.KLSemantics.Klstep28.Block24

open Convexity

namespace MartonPFR.Certificate.Klstep28.Semantic

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def linked : Array Nat := #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227]

def entries : Array CheckedKLRow := #[entry1, entry2, entry3, entry4, entry5, entry6, entry7, entry8, entry9, entry10, entry11, entry12, entry13, entry14, entry15, entry16, entry17, entry18, entry19, entry20, entry21, entry22, entry23, entry24, entry25, entry26, entry27, entry28, entry29, entry30, entry31, entry32, entry33, entry34, entry35, entry36, entry37, entry38, entry39, entry40, entry41, entry42, entry43, entry44, entry45, entry46, entry47, entry48, entry49, entry50, entry51, entry52, entry53, entry54, entry55, entry56, entry57, entry58, entry59, entry60, entry61, entry62, entry63, entry64, entry65, entry66, entry67, entry68, entry69, entry70, entry71, entry72, entry73, entry74, entry75, entry76, entry77, entry78, entry79, entry80, entry81, entry82, entry83, entry84, entry85, entry86, entry87, entry88, entry89, entry90, entry91, entry92, entry93, entry94, entry95, entry96, entry97, entry98, entry99, entry100, entry101, entry102, entry103, entry104, entry105, entry106, entry107, entry108, entry109, entry110, entry111, entry112, entry113, entry114, entry115, entry116, entry117, entry118, entry119, entry120, entry121, entry122, entry123, entry124, entry125, entry126, entry127, entry128, entry129, entry130, entry131, entry132, entry133, entry134, entry135, entry136, entry137, entry138, entry139, entry140, entry141, entry142, entry143, entry144, entry145, entry146, entry147, entry148, entry149, entry150, entry151, entry152, entry153, entry154, entry155, entry156, entry157, entry186, entry187, entry188, entry189, entry190, entry191, entry192, entry193, entry194, entry195, entry196, entry197, entry198, entry199, entry200, entry201, entry202, entry203, entry204, entry205, entry206, entry207, entry208, entry209, entry210, entry211, entry212, entry213, entry214, entry215, entry216, entry217, entry218, entry219, entry220, entry221, entry222, entry223, entry224, entry225, entry226, entry227]

theorem allChecked : ∀ j : Fin entries.size, entries[j].valid table rows columns.size = true := by
  intro j
  obtain ⟨j,hj⟩ := j
  change j < 199 at hj
  interval_cases j
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67
  · exact checked68
  · exact checked69
  · exact checked70
  · exact checked71
  · exact checked72
  · exact checked73
  · exact checked74
  · exact checked75
  · exact checked76
  · exact checked77
  · exact checked78
  · exact checked79
  · exact checked80
  · exact checked81
  · exact checked82
  · exact checked83
  · exact checked84
  · exact checked85
  · exact checked86
  · exact checked87
  · exact checked88
  · exact checked89
  · exact checked90
  · exact checked91
  · exact checked92
  · exact checked93
  · exact checked94
  · exact checked95
  · exact checked96
  · exact checked97
  · exact checked98
  · exact checked99
  · exact checked100
  · exact checked101
  · exact checked102
  · exact checked103
  · exact checked104
  · exact checked105
  · exact checked106
  · exact checked107
  · exact checked108
  · exact checked109
  · exact checked110
  · exact checked111
  · exact checked112
  · exact checked113
  · exact checked114
  · exact checked115
  · exact checked116
  · exact checked117
  · exact checked118
  · exact checked119
  · exact checked120
  · exact checked121
  · exact checked122
  · exact checked123
  · exact checked124
  · exact checked125
  · exact checked126
  · exact checked127
  · exact checked128
  · exact checked129
  · exact checked130
  · exact checked131
  · exact checked132
  · exact checked133
  · exact checked134
  · exact checked135
  · exact checked136
  · exact checked137
  · exact checked138
  · exact checked139
  · exact checked140
  · exact checked141
  · exact checked142
  · exact checked143
  · exact checked144
  · exact checked145
  · exact checked146
  · exact checked147
  · exact checked148
  · exact checked149
  · exact checked150
  · exact checked151
  · exact checked152
  · exact checked153
  · exact checked154
  · exact checked155
  · exact checked156
  · exact checked157
  · exact checked186
  · exact checked187
  · exact checked188
  · exact checked189
  · exact checked190
  · exact checked191
  · exact checked192
  · exact checked193
  · exact checked194
  · exact checked195
  · exact checked196
  · exact checked197
  · exact checked198
  · exact checked199
  · exact checked200
  · exact checked201
  · exact checked202
  · exact checked203
  · exact checked204
  · exact checked205
  · exact checked206
  · exact checked207
  · exact checked208
  · exact checked209
  · exact checked210
  · exact checked211
  · exact checked212
  · exact checked213
  · exact checked214
  · exact checked215
  · exact checked216
  · exact checked217
  · exact checked218
  · exact checked219
  · exact checked220
  · exact checked221
  · exact checked222
  · exact checked223
  · exact checked224
  · exact checked225
  · exact checked226
  · exact checked227

theorem linked_nonnegative {G : Type} [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
    (P : StdSimplex ℝ G) (j : Fin entries.size) :
    0 ≤ evaluate columns (fun k => EntropyView.meaning table P k) entries[j].index :=
  entries[j].holds table rowsChecked (allChecked j) P

end MartonPFR.Certificate.Klstep28.Semantic
