import MartonPFR.KLCatalogData.Proof0
import MartonPFR.KLCatalogData.Proof1
import MartonPFR.KLCatalogData.Proof2
import MartonPFR.KLCatalogData.Proof3
import MartonPFR.KLCatalogData.Proof4
import MartonPFR.KLCatalogData.Proof5
import MartonPFR.KLCatalogData.Proof6
import MartonPFR.KLCatalogData.Proof7
import MartonPFR.KLCatalogData.Proof8
import MartonPFR.KLCatalogData.Proof9
import MartonPFR.KLCatalogData.Proof10
import MartonPFR.KLCatalogData.Proof11
import MartonPFR.KLCatalogData.Proof12
import MartonPFR.KLCatalogData.Proof13
import MartonPFR.KLCatalogData.Proof14
import MartonPFR.KLCatalogData.Proof15
import MartonPFR.KLCatalogData.Proof16
import MartonPFR.KLCatalogData.Proof17
import MartonPFR.KLCatalogData.Proof18
import MartonPFR.KLCatalogData.Proof19
import MartonPFR.KLCatalogData.Proof20
import MartonPFR.KLCatalogData.Proof21
import MartonPFR.KLCatalogData.Proof22
import MartonPFR.KLCatalogData.Proof23
import MartonPFR.KLCatalogData.Proof24
import MartonPFR.KLCatalogData.Proof25
import MartonPFR.KLCatalogData.Proof26
import MartonPFR.KLCatalogData.Proof27
import MartonPFR.KLCatalogData.Proof28
import MartonPFR.KLCatalogData.Proof29
import MartonPFR.KLCatalogData.Proof30
import MartonPFR.KLCatalogData.Proof31
import MartonPFR.KLCatalogData.Proof32
import MartonPFR.KLCatalogData.Proof33
import MartonPFR.KLCatalogData.Proof34
import MartonPFR.KLCatalogData.Proof35
import MartonPFR.KLCatalogData.Proof36
import MartonPFR.KLCatalogData.Proof37
import MartonPFR.KLCatalogData.Proof38
import MartonPFR.KLCatalogData.Proof39
import MartonPFR.KLCatalogData.Proof40
import MartonPFR.KLCatalogData.Proof41
import MartonPFR.KLCatalogData.Proof42
import MartonPFR.KLCatalogData.Proof43
import MartonPFR.KLCatalogData.Proof44
import MartonPFR.KLCatalogData.Proof45
import MartonPFR.KLCatalogData.Proof46
import MartonPFR.KLCatalogData.Proof47
import MartonPFR.KLCatalogData.Proof48
import MartonPFR.KLCatalogData.Proof49
import MartonPFR.KLCatalogData.Proof50
import MartonPFR.KLCatalogData.Proof51
import MartonPFR.KLCatalogData.Proof52
import MartonPFR.KLCatalogData.Proof53
import MartonPFR.KLCatalogData.Proof54
import MartonPFR.KLCatalogData.Proof55
import MartonPFR.KLCatalogData.Proof56
import MartonPFR.KLCatalogData.Proof57
import MartonPFR.KLCatalogData.Proof58
import MartonPFR.KLCatalogData.Proof59
import MartonPFR.KLCatalogData.Proof60
import MartonPFR.KLCatalogData.Proof61
import MartonPFR.KLCatalogData.Proof62
import MartonPFR.KLCatalogData.Proof63
import MartonPFR.KLCatalogData.Proof64
import MartonPFR.KLCatalogData.Proof65
import MartonPFR.KLCatalogData.Proof66
import MartonPFR.KLCatalogData.Proof67
import MartonPFR.KLCatalogData.Proof68
import MartonPFR.KLCatalogData.Proof69
import MartonPFR.KLCatalogData.Proof70
import MartonPFR.KLCatalogData.Proof71
import MartonPFR.KLCatalogData.Proof72
import MartonPFR.KLCatalogData.Proof73
import MartonPFR.KLCatalogData.Proof74
import MartonPFR.KLCatalogData.Proof75
import MartonPFR.KLCatalogData.Proof76
import MartonPFR.KLCatalogData.Proof77

open Convexity

namespace MartonPFR.Certificate.R5KL

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def sources : Array KLSource := #[source0, source1, source2, source3, source4, source5, source6, source7, source8, source9, source10, source11, source12, source13, source14, source15, source16, source17, source18, source19, source20, source21, source22, source23, source24, source25, source26, source27, source28, source29, source30, source31, source32, source33, source34, source35, source36, source37, source38, source39, source40, source41, source42, source43, source44, source45, source46, source47, source48, source49, source50, source51, source52, source53, source54, source55, source56, source57, source58, source59, source60, source61, source62, source63, source64, source65, source66, source67, source68, source69, source70, source71, source72, source73, source74, source75, source76, source77, source78, source79, source80, source81, source82, source83, source84, source85, source86, source87, source88, source89, source90, source91, source92, source93, source94, source95, source96, source97, source98, source99, source100, source101, source102, source103, source104, source105, source106, source107, source108, source109, source110, source111, source112, source113, source114, source115, source116, source117, source118, source119, source120, source121, source122, source123, source124, source125, source126, source127, source128, source129, source130, source131, source132, source133, source134, source135, source136, source137, source138, source139, source140, source141, source142, source143, source144, source145, source146, source147, source148, source149, source150, source151, source152, source153, source154, source155, source156, source157, source158, source159, source160, source161, source162, source163, source164, source165, source166, source167, source168, source169, source170, source171, source172, source173, source174, source175, source176, source177, source178, source179, source180, source181, source182, source183, source184, source185, source186, source187, source188, source189, source190, source191, source192, source193, source194, source195, source196, source197, source198, source199, source200, source201, source202, source203, source204, source205, source206, source207, source208, source209, source210, source211, source212, source213, source214, source215, source216, source217, source218, source219, source220, source221, source222, source223, source224, source225, source226, source227, source228, source229, source230, source231, source232, source233, source234, source235, source236, source237, source238, source239, source240, source241, source242, source243, source244, source245, source246, source247, source248, source249, source250, source251, source252, source253, source254, source255, source256, source257, source258, source259, source260, source261, source262, source263, source264, source265, source266, source267, source268, source269, source270, source271, source272, source273, source274, source275, source276, source277, source278, source279, source280, source281, source282, source283, source284, source285, source286, source287, source288, source289, source290, source291, source292, source293, source294, source295, source296, source297, source298, source299, source300, source301, source302, source303, source304, source305, source306, source307, source308, source309, source310, source311, source312, source313, source314, source315, source316, source317, source318, source319, source320, source321, source322, source323, source324, source325, source326, source327, source328, source329, source330, source331, source332, source333, source334, source335, source336, source337, source338, source339, source340, source341, source342, source343, source344, source345, source346, source347, source348, source349, source350, source351, source352, source353, source354, source355, source356, source357, source358, source359, source360, source361, source362, source363, source364, source365, source366, source367, source368, source369, source370, source371, source372, source373, source374, source375, source376, source377, source378, source379, source380, source381, source382, source383, source384, source385, source386]

theorem sourcesChecked (i : Fin sources.size) : sources[i].check meanings = true := by
  obtain ⟨i,hi⟩ := i
  change i < 387 at hi
  interval_cases i
  · exact checked0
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
  · exact checked158
  · exact checked159
  · exact checked160
  · exact checked161
  · exact checked162
  · exact checked163
  · exact checked164
  · exact checked165
  · exact checked166
  · exact checked167
  · exact checked168
  · exact checked169
  · exact checked170
  · exact checked171
  · exact checked172
  · exact checked173
  · exact checked174
  · exact checked175
  · exact checked176
  · exact checked177
  · exact checked178
  · exact checked179
  · exact checked180
  · exact checked181
  · exact checked182
  · exact checked183
  · exact checked184
  · exact checked185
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
  · exact checked228
  · exact checked229
  · exact checked230
  · exact checked231
  · exact checked232
  · exact checked233
  · exact checked234
  · exact checked235
  · exact checked236
  · exact checked237
  · exact checked238
  · exact checked239
  · exact checked240
  · exact checked241
  · exact checked242
  · exact checked243
  · exact checked244
  · exact checked245
  · exact checked246
  · exact checked247
  · exact checked248
  · exact checked249
  · exact checked250
  · exact checked251
  · exact checked252
  · exact checked253
  · exact checked254
  · exact checked255
  · exact checked256
  · exact checked257
  · exact checked258
  · exact checked259
  · exact checked260
  · exact checked261
  · exact checked262
  · exact checked263
  · exact checked264
  · exact checked265
  · exact checked266
  · exact checked267
  · exact checked268
  · exact checked269
  · exact checked270
  · exact checked271
  · exact checked272
  · exact checked273
  · exact checked274
  · exact checked275
  · exact checked276
  · exact checked277
  · exact checked278
  · exact checked279
  · exact checked280
  · exact checked281
  · exact checked282
  · exact checked283
  · exact checked284
  · exact checked285
  · exact checked286
  · exact checked287
  · exact checked288
  · exact checked289
  · exact checked290
  · exact checked291
  · exact checked292
  · exact checked293
  · exact checked294
  · exact checked295
  · exact checked296
  · exact checked297
  · exact checked298
  · exact checked299
  · exact checked300
  · exact checked301
  · exact checked302
  · exact checked303
  · exact checked304
  · exact checked305
  · exact checked306
  · exact checked307
  · exact checked308
  · exact checked309
  · exact checked310
  · exact checked311
  · exact checked312
  · exact checked313
  · exact checked314
  · exact checked315
  · exact checked316
  · exact checked317
  · exact checked318
  · exact checked319
  · exact checked320
  · exact checked321
  · exact checked322
  · exact checked323
  · exact checked324
  · exact checked325
  · exact checked326
  · exact checked327
  · exact checked328
  · exact checked329
  · exact checked330
  · exact checked331
  · exact checked332
  · exact checked333
  · exact checked334
  · exact checked335
  · exact checked336
  · exact checked337
  · exact checked338
  · exact checked339
  · exact checked340
  · exact checked341
  · exact checked342
  · exact checked343
  · exact checked344
  · exact checked345
  · exact checked346
  · exact checked347
  · exact checked348
  · exact checked349
  · exact checked350
  · exact checked351
  · exact checked352
  · exact checked353
  · exact checked354
  · exact checked355
  · exact checked356
  · exact checked357
  · exact checked358
  · exact checked359
  · exact checked360
  · exact checked361
  · exact checked362
  · exact checked363
  · exact checked364
  · exact checked365
  · exact checked366
  · exact checked367
  · exact checked368
  · exact checked369
  · exact checked370
  · exact checked371
  · exact checked372
  · exact checked373
  · exact checked374
  · exact checked375
  · exact checked376
  · exact checked377
  · exact checked378
  · exact checked379
  · exact checked380
  · exact checked381
  · exact checked382
  · exact checked383
  · exact checked384
  · exact checked385
  · exact checked386

end MartonPFR.Certificate.R5KL
