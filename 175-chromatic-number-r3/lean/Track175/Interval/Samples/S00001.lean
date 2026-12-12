module

public import Track175.Interval.Batch
import Track175.Interval.Candidates

namespace Track175.Interval.Exact
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem earned1 : Batch 1 [899160907292] :=
  ⟨[node% 1], by decide +kernel⟩
private theorem earned2 : Batch 2 [648865797914] :=
  ⟨[node% 2], by decide +kernel⟩
private theorem earned3 : Batch 3 [366629383144] :=
  ⟨[node% 3], by decide +kernel⟩
private theorem earned4 : Batch 4 [153829871074] :=
  ⟨[node% 4], by decide +kernel⟩
private theorem earned5 : Batch 5 [42738742856] :=
  ⟨[node% 5], by decide +kernel⟩
private theorem earned6 : Batch 6 [5769229358] :=
  ⟨[node% 6], by decide +kernel⟩
private theorem earned7 : Batch 7 [61752083] :=
  ⟨[node% 7], by decide +kernel⟩
private theorem earned8 : Batch 8 [130702552] :=
  ⟨[node% 8], by decide +kernel⟩
private theorem earned9 : Batch 9 [17702404] :=
  ⟨[node% 9], by decide +kernel⟩
private theorem earned10 : Batch 10 [467371758] :=
  ⟨[node% 10], by decide +kernel⟩
private theorem earned11 : Batch 11 [1102946474] :=
  ⟨[node% 11], by decide +kernel⟩
private theorem earned12 : Batch 12 [996593769] :=
  ⟨[node% 12], by decide +kernel⟩
private theorem earned13 : Batch 13 [415818629] :=
  ⟨[node% 13], by decide +kernel⟩
private theorem earned14 : Batch 14 [66534622] :=
  ⟨[node% 14], by decide +kernel⟩
private theorem earned15 : Batch 15 [15711093] :=
  ⟨[node% 15], by decide +kernel⟩
private theorem earned16 : Batch 16 [15840939] :=
  ⟨[node% 16], by decide +kernel⟩
private theorem earned17 : Batch 17 [72660461] :=
  ⟨[node% 17], by decide +kernel⟩
private theorem earned18 : Batch 18 [240248151] :=
  ⟨[node% 18], by decide +kernel⟩
private theorem earned19 : Batch 19 [343647018] :=
  ⟨[node% 19], by decide +kernel⟩
private theorem earned20 : Batch 20 [240311716] :=
  ⟨[node% 20], by decide +kernel⟩
private theorem earned21 : Batch 21 [68182400] :=
  ⟨[node% 21], by decide +kernel⟩
private theorem earned22 : Batch 22 [14856684] :=
  ⟨[node% 22], by decide +kernel⟩
private theorem earned23 : Batch 23 [51816549] :=
  ⟨[node% 23], by decide +kernel⟩
private theorem earned24 : Batch 24 [57197692] :=
  ⟨[node% 24], by decide +kernel⟩
private theorem earned25 : Batch 25 [26094378] :=
  ⟨[node% 25], by decide +kernel⟩
private theorem earned26 : Batch 26 [16095049] :=
  ⟨[node% 26], by decide +kernel⟩
private theorem earned27 : Batch 27 [19702423] :=
  ⟨[node% 27], by decide +kernel⟩
private theorem earned28 : Batch 28 [16776462] :=
  ⟨[node% 28], by decide +kernel⟩
private theorem earned29 : Batch 29 [49766682] :=
  ⟨[node% 29], by decide +kernel⟩
private theorem earned30 : Batch 30 [138294725] :=
  ⟨[node% 30], by decide +kernel⟩
private theorem earned31 : Batch 31 [202392327] :=
  ⟨[node% 31], by decide +kernel⟩
private theorem earned32 : Batch 32 [166807190] :=
  ⟨[node% 32], by decide +kernel⟩
private theorem earned33 : Batch 33 [75324070] :=
  ⟨[node% 33], by decide +kernel⟩
private theorem earned34 : Batch 34 [19592820] :=
  ⟨[node% 34], by decide +kernel⟩
private theorem earned35 : Batch 35 [13948948] :=
  ⟨[node% 35], by decide +kernel⟩
private theorem earned36 : Batch 36 [15662091] :=
  ⟨[node% 36], by decide +kernel⟩
private theorem earned37 : Batch 37 [13929034] :=
  ⟨[node% 37], by decide +kernel⟩
private theorem earned38 : Batch 38 [23431537] :=
  ⟨[node% 38], by decide +kernel⟩
private theorem earned39 : Batch 39 [32678790] :=
  ⟨[node% 39], by decide +kernel⟩
private theorem earned40 : Batch 40 [25408750] :=
  ⟨[node% 40], by decide +kernel⟩
private theorem earned41 : Batch 41 [17364690] :=
  ⟨[node% 41], by decide +kernel⟩
private theorem earned42 : Batch 42 [21332144] :=
  ⟨[node% 42], by decide +kernel⟩
private theorem earned43 : Batch 43 [20538608] :=
  ⟨[node% 43], by decide +kernel⟩
private theorem earned44 : Batch 44 [16642414] :=
  ⟨[node% 44], by decide +kernel⟩
private theorem earned45 : Batch 45 [36854319] :=
  ⟨[node% 45], by decide +kernel⟩
private theorem earned46 : Batch 46 [55525355] :=
  ⟨[node% 46], by decide +kernel⟩
private theorem earned47 : Batch 47 [23068572] :=
  ⟨[node% 47], by decide +kernel⟩
private theorem earned48 : Batch 48 [46249194] :=
  ⟨[node% 48], by decide +kernel⟩
private theorem earned49 : Batch 49 [362412361] :=
  ⟨[node% 49], by decide +kernel⟩
private theorem earned50 : Batch 50 [933323088] :=
  ⟨[node% 50], by decide +kernel⟩
private theorem earned51 : Batch 51 [1226720393] :=
  ⟨[node% 51], by decide +kernel⟩
private theorem earned52 : Batch 52 [792496260] :=
  ⟨[node% 52], by decide +kernel⟩
private theorem earned53 : Batch 53 [97957604] :=
  ⟨[node% 53], by decide +kernel⟩
private theorem earned54 : Batch 54 [327812735] :=
  ⟨[node% 54], by decide +kernel⟩
private theorem earned55 : Batch 55 [1975613000] :=
  ⟨[node% 55], by decide +kernel⟩
private theorem earned56 : Batch 56 [3867552170] :=
  ⟨[node% 56], by decide +kernel⟩
private theorem earned57 : Batch 57 [4139068393] :=
  ⟨[node% 57], by decide +kernel⟩
private theorem earned58 : Batch 58 [2358522000] :=
  ⟨[node% 58], by decide +kernel⟩
private theorem earned59 : Batch 59 [329620436] :=
  ⟨[node% 59], by decide +kernel⟩
private theorem earned60 : Batch 60 [405689807] :=
  ⟨[node% 60], by decide +kernel⟩
private theorem earned61 : Batch 61 [3000486055] :=
  ⟨[node% 61], by decide +kernel⟩
private theorem earned62 : Batch 62 [5991417964] :=
  ⟨[node% 62], by decide +kernel⟩
private theorem earned63 : Batch 63 [6713359031] :=
  ⟨[node% 63], by decide +kernel⟩
private theorem earned64 : Batch 64 [4525863757] :=
  ⟨[node% 64], by decide +kernel⟩
private theorem earned65 : Batch 65 [1401543788] :=
  ⟨[node% 65], by decide +kernel⟩
private theorem earned66 : Batch 66 [17131581] :=
  ⟨[node% 66], by decide +kernel⟩
private theorem earned67 : Batch 67 [1255727697] :=
  ⟨[node% 67], by decide +kernel⟩
private theorem earned68 : Batch 68 [3512303439] :=
  ⟨[node% 68], by decide +kernel⟩
private theorem earned69 : Batch 69 [4386415233] :=
  ⟨[node% 69], by decide +kernel⟩
private theorem earned70 : Batch 70 [3036167106] :=
  ⟨[node% 70], by decide +kernel⟩
private theorem earned71 : Batch 71 [878592956] :=
  ⟨[node% 71], by decide +kernel⟩
private theorem earned72 : Batch 72 [21259148] :=
  ⟨[node% 72], by decide +kernel⟩
private theorem earned73 : Batch 73 [1099587442] :=
  ⟨[node% 73], by decide +kernel⟩
private theorem earned74 : Batch 74 [2740460160] :=
  ⟨[node% 74], by decide +kernel⟩
private theorem earned75 : Batch 75 [3117798228] :=
  ⟨[node% 75], by decide +kernel⟩
private theorem earned76 : Batch 76 [1872752898] :=
  ⟨[node% 76], by decide +kernel⟩
private theorem earned77 : Batch 77 [367319634] :=
  ⟨[node% 77], by decide +kernel⟩
private theorem earned78 : Batch 78 [108475076] :=
  ⟨[node% 78], by decide +kernel⟩
private theorem earned79 : Batch 79 [1148736459] :=
  ⟨[node% 79], by decide +kernel⟩
private theorem earned80 : Batch 80 [2185315873] :=
  ⟨[node% 80], by decide +kernel⟩
private theorem earned81 : Batch 81 [2099314830] :=
  ⟨[node% 81], by decide +kernel⟩
private theorem earned82 : Batch 82 [1094265284] :=
  ⟨[node% 82], by decide +kernel⟩
private theorem earned83 : Batch 83 [213706624] :=
  ⟨[node% 83], by decide +kernel⟩
private theorem earned84 : Batch 84 [21492377] :=
  ⟨[node% 84], by decide +kernel⟩
private theorem earned85 : Batch 85 [139672125] :=
  ⟨[node% 85], by decide +kernel⟩
private theorem earned86 : Batch 86 [75798532] :=
  ⟨[node% 86], by decide +kernel⟩
private theorem earned87 : Batch 87 [36695901] :=
  ⟨[node% 87], by decide +kernel⟩
private theorem earned88 : Batch 88 [529168229] :=
  ⟨[node% 88], by decide +kernel⟩
private theorem earned89 : Batch 89 [1346495145] :=
  ⟨[node% 89], by decide +kernel⟩
private theorem earned90 : Batch 90 [1548877869] :=
  ⟨[node% 90], by decide +kernel⟩
private theorem earned91 : Batch 91 [747707376] :=
  ⟨[node% 91], by decide +kernel⟩
private theorem earned92 : Batch 92 [20681123] :=
  ⟨[node% 92], by decide +kernel⟩
private theorem earned93 : Batch 93 [897872772] :=
  ⟨[node% 93], by decide +kernel⟩
private theorem earned94 : Batch 94 [3281728782] :=
  ⟨[node% 94], by decide +kernel⟩
private theorem earned95 : Batch 95 [4946110324] :=
  ⟨[node% 95], by decide +kernel⟩
private theorem earned96 : Batch 96 [3830779216] :=
  ⟨[node% 96], by decide +kernel⟩
private theorem earned97 : Batch 97 [946428882] :=
  ⟨[node% 97], by decide +kernel⟩
private theorem earned98 : Batch 98 [334548494] :=
  ⟨[node% 98], by decide +kernel⟩
private theorem earned99 : Batch 99 [5320332621] :=
  ⟨[node% 99], by decide +kernel⟩
private theorem earned100 : Batch 100 [14598144157] :=
  ⟨[node% 100], by decide +kernel⟩
private theorem earned101 : Batch 101 [22568260079] :=
  ⟨[node% 101], by decide +kernel⟩
private theorem earned102 : Batch 102 [24209883955] :=
  ⟨[node% 102], by decide +kernel⟩
private theorem earned103 : Batch 103 [19755133137] :=
  ⟨[node% 103], by decide +kernel⟩
private theorem earned104 : Batch 104 [14218700134] :=
  ⟨[node% 104], by decide +kernel⟩
private theorem earned105 : Batch 105 [12154816336] :=
  ⟨[node% 105], by decide +kernel⟩
private theorem earned106 : Batch 106 [13230036630] :=
  ⟨[node% 106], by decide +kernel⟩
private theorem earned107 : Batch 107 [13388785554] :=
  ⟨[node% 107], by decide +kernel⟩
private theorem earned108 : Batch 108 [10210492268] :=
  ⟨[node% 108], by decide +kernel⟩
private theorem earned109 : Batch 109 [6337068729] :=
  ⟨[node% 109], by decide +kernel⟩
private theorem earned110 : Batch 110 [6935592809] :=
  ⟨[node% 110], by decide +kernel⟩
private theorem earned111 : Batch 111 [13799212218] :=
  ⟨[node% 111], by decide +kernel⟩
private theorem earned112 : Batch 112 [22533503461] :=
  ⟨[node% 112], by decide +kernel⟩
private theorem earned113 : Batch 113 [26110504799] :=
  ⟨[node% 113], by decide +kernel⟩
private theorem earned114 : Batch 114 [21366165712] :=
  ⟨[node% 114], by decide +kernel⟩
private theorem earned115 : Batch 115 [11931121576] :=
  ⟨[node% 115], by decide +kernel⟩
private theorem earned116 : Batch 116 [4736988982] :=
  ⟨[node% 116], by decide +kernel⟩
private theorem earned117 : Batch 117 [3669079049] :=
  ⟨[node% 117], by decide +kernel⟩
private theorem earned118 : Batch 118 [6561212180] :=
  ⟨[node% 118], by decide +kernel⟩
private theorem earned119 : Batch 119 [8143198221] :=
  ⟨[node% 119], by decide +kernel⟩
private theorem earned120 : Batch 120 [5640498803] :=
  ⟨[node% 120], by decide +kernel⟩
private theorem earned121 : Batch 121 [1401184933] :=
  ⟨[node% 121], by decide +kernel⟩
private theorem earned122 : Batch 122 [200952666] :=
  ⟨[node% 122], by decide +kernel⟩
private theorem earned123 : Batch 123 [4194227011] :=
  ⟨[node% 123], by decide +kernel⟩
private theorem earned124 : Batch 124 [10574799050] :=
  ⟨[node% 124], by decide +kernel⟩
private theorem earned125 : Batch 125 [14113747687] :=
  ⟨[node% 125], by decide +kernel⟩
private theorem earned126 : Batch 126 [11977316131] :=
  ⟨[node% 126], by decide +kernel⟩
private theorem earned127 : Batch 127 [6219899884] :=
  ⟨[node% 127], by decide +kernel⟩
private theorem earned128 : Batch 128 [1759265258] :=
  ⟨[node% 128], by decide +kernel⟩
private theorem earned129 : Batch 129 [1910683205] :=
  ⟨[node% 129], by decide +kernel⟩
private theorem earned130 : Batch 130 [5639711492] :=
  ⟨[node% 130], by decide +kernel⟩
private theorem earned131 : Batch 131 [8864840973] :=
  ⟨[node% 131], by decide +kernel⟩
private theorem earned132 : Batch 132 [8346955564] :=
  ⟨[node% 132], by decide +kernel⟩
private theorem earned133 : Batch 133 [4507971792] :=
  ⟨[node% 133], by decide +kernel⟩
private theorem earned134 : Batch 134 [772263896] :=
  ⟨[node% 134], by decide +kernel⟩
private theorem earned135 : Batch 135 [311701846] :=
  ⟨[node% 135], by decide +kernel⟩
private theorem earned136 : Batch 136 [3277232384] :=
  ⟨[node% 136], by decide +kernel⟩
private theorem earned137 : Batch 137 [6873878600] :=
  ⟨[node% 137], by decide +kernel⟩
private theorem earned138 : Batch 138 [7947089761] :=
  ⟨[node% 138], by decide +kernel⟩
private theorem earned139 : Batch 139 [5658403307] :=
  ⟨[node% 139], by decide +kernel⟩
private theorem earned140 : Batch 140 [2019174955] :=
  ⟨[node% 140], by decide +kernel⟩
private theorem earned141 : Batch 141 [39978472] :=
  ⟨[node% 141], by decide +kernel⟩
private theorem earned142 : Batch 142 [1192722601] :=
  ⟨[node% 142], by decide +kernel⟩
private theorem earned143 : Batch 143 [4277092601] :=
  ⟨[node% 143], by decide +kernel⟩
private theorem earned144 : Batch 144 [6525120640] :=
  ⟨[node% 144], by decide +kernel⟩
private theorem earned145 : Batch 145 [5965674041] :=
  ⟨[node% 145], by decide +kernel⟩
private theorem earned146 : Batch 146 [3090296944] :=
  ⟨[node% 146], by decide +kernel⟩
private theorem earned147 : Batch 147 [434702907] :=
  ⟨[node% 147], by decide +kernel⟩
private theorem earned148 : Batch 148 [390119896] :=
  ⟨[node% 148], by decide +kernel⟩
private theorem earned149 : Batch 149 [3072135524] :=
  ⟨[node% 149], by decide +kernel⟩
private theorem earned150 : Batch 150 [6130807366] :=
  ⟨[node% 150], by decide +kernel⟩
private theorem earned151 : Batch 151 [6795477579] :=
  ⟨[node% 151], by decide +kernel⟩
private theorem earned152 : Batch 152 [4435790791] :=
  ⟨[node% 152], by decide +kernel⟩
private theorem earned153 : Batch 153 [1281728788] :=
  ⟨[node% 153], by decide +kernel⟩
private theorem earned154 : Batch 154 [471071628] :=
  ⟨[node% 154], by decide +kernel⟩
private theorem earned155 : Batch 155 [3093482079] :=
  ⟨[node% 155], by decide +kernel⟩
private theorem earned156 : Batch 156 [7021553788] :=
  ⟨[node% 156], by decide +kernel⟩
private theorem earned157 : Batch 157 [8772351619] :=
  ⟨[node% 157], by decide +kernel⟩
private theorem earned158 : Batch 158 [6735259541] :=
  ⟨[node% 158], by decide +kernel⟩
private theorem earned159 : Batch 159 [2687778014] :=
  ⟨[node% 159], by decide +kernel⟩
private theorem earned160 : Batch 160 [120221429] :=
  ⟨[node% 160], by decide +kernel⟩
private theorem earned161 : Batch 161 [983793319] :=
  ⟨[node% 161], by decide +kernel⟩
private theorem earned162 : Batch 162 [3980358337] :=
  ⟨[node% 162], by decide +kernel⟩
private theorem earned163 : Batch 163 [5956117440] :=
  ⟨[node% 163], by decide +kernel⟩
private theorem earned164 : Batch 164 [4957994520] :=
  ⟨[node% 164], by decide +kernel⟩
private theorem earned165 : Batch 165 [2016803687] :=
  ⟨[node% 165], by decide +kernel⟩
private theorem earned166 : Batch 166 [61976155] :=
  ⟨[node% 166], by decide +kernel⟩
private theorem earned167 : Batch 167 [1109352358] :=
  ⟨[node% 167], by decide +kernel⟩
private theorem earned168 : Batch 168 [4383681583] :=
  ⟨[node% 168], by decide +kernel⟩
private theorem earned169 : Batch 169 [7050265294] :=
  ⟨[node% 169], by decide +kernel⟩
private theorem earned170 : Batch 170 [6794697694] :=
  ⟨[node% 170], by decide +kernel⟩
private theorem earned171 : Batch 171 [3868858092] :=
  ⟨[node% 171], by decide +kernel⟩
private theorem earned172 : Batch 172 [803848436] :=
  ⟨[node% 172], by decide +kernel⟩
private theorem earned173 : Batch 173 [138347435] :=
  ⟨[node% 173], by decide +kernel⟩
private theorem earned174 : Batch 174 [2242025457] :=
  ⟨[node% 174], by decide +kernel⟩
private theorem earned175 : Batch 175 [5122489845] :=
  ⟨[node% 175], by decide +kernel⟩
private theorem earned176 : Batch 176 [6267820261] :=
  ⟨[node% 176], by decide +kernel⟩
private theorem earned177 : Batch 177 [4810007596] :=
  ⟨[node% 177], by decide +kernel⟩
private theorem earned178 : Batch 178 [2140011314] :=
  ⟨[node% 178], by decide +kernel⟩
private theorem earned179 : Batch 179 [574848311] :=
  ⟨[node% 179], by decide +kernel⟩
private theorem earned180 : Batch 180 [1358231130] :=
  ⟨[node% 180], by decide +kernel⟩
private theorem earned181 : Batch 181 [3705581830] :=
  ⟨[node% 181], by decide +kernel⟩
private theorem earned182 : Batch 182 [5565639069] :=
  ⟨[node% 182], by decide +kernel⟩
private theorem earned183 : Batch 183 [5330757484] :=
  ⟨[node% 183], by decide +kernel⟩
private theorem earned184 : Batch 184 [3107772707] :=
  ⟨[node% 184], by decide +kernel⟩
private theorem earned185 : Batch 185 [663038110] :=
  ⟨[node% 185], by decide +kernel⟩
private theorem earned186 : Batch 186 [154443723] :=
  ⟨[node% 186], by decide +kernel⟩
private theorem earned187 : Batch 187 [2518298146] :=
  ⟨[node% 187], by decide +kernel⟩
private theorem earned188 : Batch 188 [6590274960] :=
  ⟨[node% 188], by decide +kernel⟩
private theorem earned189 : Batch 189 [9690220945] :=
  ⟨[node% 189], by decide +kernel⟩
private theorem earned190 : Batch 190 [9509951815] :=
  ⟨[node% 190], by decide +kernel⟩
private theorem earned191 : Batch 191 [6037353778] :=
  ⟨[node% 191], by decide +kernel⟩
private theorem earned192 : Batch 192 [1827913368] :=
  ⟨[node% 192], by decide +kernel⟩
private theorem earned193 : Batch 193 [11206645] :=
  ⟨[node% 193], by decide +kernel⟩
private theorem earned194 : Batch 194 [1503739871] :=
  ⟨[node% 194], by decide +kernel⟩
private theorem earned195 : Batch 195 [4062431827] :=
  ⟨[node% 195], by decide +kernel⟩
private theorem earned196 : Batch 196 [4463591906] :=
  ⟨[node% 196], by decide +kernel⟩
private theorem earned197 : Batch 197 [2038854463] :=
  ⟨[node% 197], by decide +kernel⟩
private theorem earned198 : Batch 198 [15780678] :=
  ⟨[node% 198], by decide +kernel⟩
private theorem earned199 : Batch 199 [2830405757] :=
  ⟨[node% 199], by decide +kernel⟩
private theorem earned200 : Batch 200 [11576090748] :=
  ⟨[node% 200], by decide +kernel⟩
private theorem earned201 : Batch 201 [22059809511] :=
  ⟨[node% 201], by decide +kernel⟩
private theorem earned202 : Batch 202 [27814319741] :=
  ⟨[node% 202], by decide +kernel⟩
private theorem earned203 : Batch 203 [25574089044] :=
  ⟨[node% 203], by decide +kernel⟩
private theorem earned204 : Batch 204 [18023451846] :=
  ⟨[node% 204], by decide +kernel⟩
private theorem earned205 : Batch 205 [11102227339] :=
  ⟨[node% 205], by decide +kernel⟩
private theorem earned206 : Batch 206 [8534145756] :=
  ⟨[node% 206], by decide +kernel⟩
private theorem earned207 : Batch 207 [9014647688] :=
  ⟨[node% 207], by decide +kernel⟩
private theorem earned208 : Batch 208 [8689043621] :=
  ⟨[node% 208], by decide +kernel⟩
private theorem earned209 : Batch 209 [6050403539] :=
  ⟨[node% 209], by decide +kernel⟩
private theorem earned210 : Batch 210 [3956905492] :=
  ⟨[node% 210], by decide +kernel⟩
private theorem earned211 : Batch 211 [6618220358] :=
  ⟨[node% 211], by decide +kernel⟩
private theorem earned212 : Batch 212 [14735656801] :=
  ⟨[node% 212], by decide +kernel⟩
private theorem earned213 : Batch 213 [23907720773] :=
  ⟨[node% 213], by decide +kernel⟩
private theorem earned214 : Batch 214 [28053459966] :=
  ⟨[node% 214], by decide +kernel⟩
private theorem earned215 : Batch 215 [24568410450] :=
  ⟨[node% 215], by decide +kernel⟩
private theorem earned216 : Batch 216 [16322721223] :=
  ⟨[node% 216], by decide +kernel⟩
private theorem earned217 : Batch 217 [8822880732] :=
  ⟨[node% 217], by decide +kernel⟩
private theorem earned218 : Batch 218 [5463758731] :=
  ⟨[node% 218], by decide +kernel⟩
private theorem earned219 : Batch 219 [5305674391] :=
  ⟨[node% 219], by decide +kernel⟩
private theorem earned220 : Batch 220 [5068312916] :=
  ⟨[node% 220], by decide +kernel⟩
private theorem earned221 : Batch 221 [2984771553] :=
  ⟨[node% 221], by decide +kernel⟩
private theorem earned222 : Batch 222 [675021721] :=
  ⟨[node% 222], by decide +kernel⟩
private theorem earned223 : Batch 223 [1399181991] :=
  ⟨[node% 223], by decide +kernel⟩
private theorem earned224 : Batch 224 [6575929970] :=
  ⟨[node% 224], by decide +kernel⟩
private theorem earned225 : Batch 225 [13967565824] :=
  ⟨[node% 225], by decide +kernel⟩
private theorem earned226 : Batch 226 [19231437637] :=
  ⟨[node% 226], by decide +kernel⟩
private theorem earned227 : Batch 227 [19393444412] :=
  ⟨[node% 227], by decide +kernel⟩
private theorem earned228 : Batch 228 [15122315421] :=
  ⟨[node% 228], by decide +kernel⟩
private theorem earned229 : Batch 229 [9871144334] :=
  ⟨[node% 229], by decide +kernel⟩
private theorem earned230 : Batch 230 [6796426155] :=
  ⟨[node% 230], by decide +kernel⟩
private theorem earned231 : Batch 231 [6274576380] :=
  ⟨[node% 231], by decide +kernel⟩
private theorem earned232 : Batch 232 [6164751213] :=
  ⟨[node% 232], by decide +kernel⟩
private theorem earned233 : Batch 233 [4404955548] :=
  ⟨[node% 233], by decide +kernel⟩
private theorem earned234 : Batch 234 [1418930232] :=
  ⟨[node% 234], by decide +kernel⟩
private theorem earned235 : Batch 235 [34879120] :=
  ⟨[node% 235], by decide +kernel⟩
private theorem earned236 : Batch 236 [2928423337] :=
  ⟨[node% 236], by decide +kernel⟩
private theorem earned237 : Batch 237 [9891791869] :=
  ⟨[node% 237], by decide +kernel⟩
private theorem earned238 : Batch 238 [17446173242] :=
  ⟨[node% 238], by decide +kernel⟩
private theorem earned239 : Batch 239 [21277872602] :=
  ⟨[node% 239], by decide +kernel⟩
private theorem earned240 : Batch 240 [19499794523] :=
  ⟨[node% 240], by decide +kernel⟩
private theorem earned241 : Batch 241 [13987846669] :=
  ⟨[node% 241], by decide +kernel⟩
private theorem earned242 : Batch 242 [8671912778] :=
  ⟨[node% 242], by decide +kernel⟩
private theorem earned243 : Batch 243 [6273951949] :=
  ⟨[node% 243], by decide +kernel⟩
private theorem earned244 : Batch 244 [6325332925] :=
  ⟨[node% 244], by decide +kernel⟩
private theorem earned245 : Batch 245 [6166330820] :=
  ⟨[node% 245], by decide +kernel⟩
private theorem earned246 : Batch 246 [3960677137] :=
  ⟨[node% 246], by decide +kernel⟩
private theorem earned247 : Batch 247 [882569539] :=
  ⟨[node% 247], by decide +kernel⟩
private theorem earned248 : Batch 248 [301185416] :=
  ⟨[node% 248], by decide +kernel⟩
private theorem earned249 : Batch 249 [4534339398] :=
  ⟨[node% 249], by decide +kernel⟩
private theorem earned250 : Batch 250 [12139119137] :=
  ⟨[node% 250], by decide +kernel⟩
private theorem earned251 : Batch 251 [18455444129] :=
  ⟨[node% 251], by decide +kernel⟩
private theorem earned252 : Batch 252 [19239991993] :=
  ⟨[node% 252], by decide +kernel⟩
private theorem earned253 : Batch 253 [14264722212] :=
  ⟨[node% 253], by decide +kernel⟩
private theorem earned254 : Batch 254 [7553086392] :=
  ⟨[node% 254], by decide +kernel⟩
private theorem earned255 : Batch 255 [3892509577] :=
  ⟨[node% 255], by decide +kernel⟩
private theorem earned256 : Batch 256 [4740978869] :=
  ⟨[node% 256], by decide +kernel⟩

@[expose] public def samples1 : List ℤ := [
  899160907292, 648865797914, 366629383144, 153829871074, 42738742856, 5769229358, 61752083, 130702552,
  17702404, 467371758, 1102946474, 996593769, 415818629, 66534622, 15711093, 15840939,
  72660461, 240248151, 343647018, 240311716, 68182400, 14856684, 51816549, 57197692,
  26094378, 16095049, 19702423, 16776462, 49766682, 138294725, 202392327, 166807190,
  75324070, 19592820, 13948948, 15662091, 13929034, 23431537, 32678790, 25408750,
  17364690, 21332144, 20538608, 16642414, 36854319, 55525355, 23068572, 46249194,
  362412361, 933323088, 1226720393, 792496260, 97957604, 327812735, 1975613000, 3867552170,
  4139068393, 2358522000, 329620436, 405689807, 3000486055, 5991417964, 6713359031, 4525863757,
  1401543788, 17131581, 1255727697, 3512303439, 4386415233, 3036167106, 878592956, 21259148,
  1099587442, 2740460160, 3117798228, 1872752898, 367319634, 108475076, 1148736459, 2185315873,
  2099314830, 1094265284, 213706624, 21492377, 139672125, 75798532, 36695901, 529168229,
  1346495145, 1548877869, 747707376, 20681123, 897872772, 3281728782, 4946110324, 3830779216,
  946428882, 334548494, 5320332621, 14598144157, 22568260079, 24209883955, 19755133137, 14218700134,
  12154816336, 13230036630, 13388785554, 10210492268, 6337068729, 6935592809, 13799212218, 22533503461,
  26110504799, 21366165712, 11931121576, 4736988982, 3669079049, 6561212180, 8143198221, 5640498803,
  1401184933, 200952666, 4194227011, 10574799050, 14113747687, 11977316131, 6219899884, 1759265258,
  1910683205, 5639711492, 8864840973, 8346955564, 4507971792, 772263896, 311701846, 3277232384,
  6873878600, 7947089761, 5658403307, 2019174955, 39978472, 1192722601, 4277092601, 6525120640,
  5965674041, 3090296944, 434702907, 390119896, 3072135524, 6130807366, 6795477579, 4435790791,
  1281728788, 471071628, 3093482079, 7021553788, 8772351619, 6735259541, 2687778014, 120221429,
  983793319, 3980358337, 5956117440, 4957994520, 2016803687, 61976155, 1109352358, 4383681583,
  7050265294, 6794697694, 3868858092, 803848436, 138347435, 2242025457, 5122489845, 6267820261,
  4810007596, 2140011314, 574848311, 1358231130, 3705581830, 5565639069, 5330757484, 3107772707,
  663038110, 154443723, 2518298146, 6590274960, 9690220945, 9509951815, 6037353778, 1827913368,
  11206645, 1503739871, 4062431827, 4463591906, 2038854463, 15780678, 2830405757, 11576090748,
  22059809511, 27814319741, 25574089044, 18023451846, 11102227339, 8534145756, 9014647688, 8689043621,
  6050403539, 3956905492, 6618220358, 14735656801, 23907720773, 28053459966, 24568410450, 16322721223,
  8822880732, 5463758731, 5305674391, 5068312916, 2984771553, 675021721, 1399181991, 6575929970,
  13967565824, 19231437637, 19393444412, 15122315421, 9871144334, 6796426155, 6274576380, 6164751213,
  4404955548, 1418930232, 34879120, 2928423337, 9891791869, 17446173242, 21277872602, 19499794523,
  13987846669, 8671912778, 6273951949, 6325332925, 6166330820, 3960677137, 882569539, 301185416,
  4534339398, 12139119137, 18455444129, 19239991993, 14264722212, 7553086392, 3892509577, 4740978869]

public theorem verified1 : Batch 1 samples1 :=
  (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append earned1 earned2) (Batch.append earned3 earned4)) (Batch.append (Batch.append earned5 earned6) (Batch.append earned7 earned8))) (Batch.append (Batch.append (Batch.append earned9 earned10) (Batch.append earned11 earned12)) (Batch.append (Batch.append earned13 earned14) (Batch.append earned15 earned16)))) (Batch.append (Batch.append (Batch.append (Batch.append earned17 earned18) (Batch.append earned19 earned20)) (Batch.append (Batch.append earned21 earned22) (Batch.append earned23 earned24))) (Batch.append (Batch.append (Batch.append earned25 earned26) (Batch.append earned27 earned28)) (Batch.append (Batch.append earned29 earned30) (Batch.append earned31 earned32))))) (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append earned33 earned34) (Batch.append earned35 earned36)) (Batch.append (Batch.append earned37 earned38) (Batch.append earned39 earned40))) (Batch.append (Batch.append (Batch.append earned41 earned42) (Batch.append earned43 earned44)) (Batch.append (Batch.append earned45 earned46) (Batch.append earned47 earned48)))) (Batch.append (Batch.append (Batch.append (Batch.append earned49 earned50) (Batch.append earned51 earned52)) (Batch.append (Batch.append earned53 earned54) (Batch.append earned55 earned56))) (Batch.append (Batch.append (Batch.append earned57 earned58) (Batch.append earned59 earned60)) (Batch.append (Batch.append earned61 earned62) (Batch.append earned63 earned64)))))) (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append earned65 earned66) (Batch.append earned67 earned68)) (Batch.append (Batch.append earned69 earned70) (Batch.append earned71 earned72))) (Batch.append (Batch.append (Batch.append earned73 earned74) (Batch.append earned75 earned76)) (Batch.append (Batch.append earned77 earned78) (Batch.append earned79 earned80)))) (Batch.append (Batch.append (Batch.append (Batch.append earned81 earned82) (Batch.append earned83 earned84)) (Batch.append (Batch.append earned85 earned86) (Batch.append earned87 earned88))) (Batch.append (Batch.append (Batch.append earned89 earned90) (Batch.append earned91 earned92)) (Batch.append (Batch.append earned93 earned94) (Batch.append earned95 earned96))))) (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append earned97 earned98) (Batch.append earned99 earned100)) (Batch.append (Batch.append earned101 earned102) (Batch.append earned103 earned104))) (Batch.append (Batch.append (Batch.append earned105 earned106) (Batch.append earned107 earned108)) (Batch.append (Batch.append earned109 earned110) (Batch.append earned111 earned112)))) (Batch.append (Batch.append (Batch.append (Batch.append earned113 earned114) (Batch.append earned115 earned116)) (Batch.append (Batch.append earned117 earned118) (Batch.append earned119 earned120))) (Batch.append (Batch.append (Batch.append earned121 earned122) (Batch.append earned123 earned124)) (Batch.append (Batch.append earned125 earned126) (Batch.append earned127 earned128))))))) (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append earned129 earned130) (Batch.append earned131 earned132)) (Batch.append (Batch.append earned133 earned134) (Batch.append earned135 earned136))) (Batch.append (Batch.append (Batch.append earned137 earned138) (Batch.append earned139 earned140)) (Batch.append (Batch.append earned141 earned142) (Batch.append earned143 earned144)))) (Batch.append (Batch.append (Batch.append (Batch.append earned145 earned146) (Batch.append earned147 earned148)) (Batch.append (Batch.append earned149 earned150) (Batch.append earned151 earned152))) (Batch.append (Batch.append (Batch.append earned153 earned154) (Batch.append earned155 earned156)) (Batch.append (Batch.append earned157 earned158) (Batch.append earned159 earned160))))) (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append earned161 earned162) (Batch.append earned163 earned164)) (Batch.append (Batch.append earned165 earned166) (Batch.append earned167 earned168))) (Batch.append (Batch.append (Batch.append earned169 earned170) (Batch.append earned171 earned172)) (Batch.append (Batch.append earned173 earned174) (Batch.append earned175 earned176)))) (Batch.append (Batch.append (Batch.append (Batch.append earned177 earned178) (Batch.append earned179 earned180)) (Batch.append (Batch.append earned181 earned182) (Batch.append earned183 earned184))) (Batch.append (Batch.append (Batch.append earned185 earned186) (Batch.append earned187 earned188)) (Batch.append (Batch.append earned189 earned190) (Batch.append earned191 earned192)))))) (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append earned193 earned194) (Batch.append earned195 earned196)) (Batch.append (Batch.append earned197 earned198) (Batch.append earned199 earned200))) (Batch.append (Batch.append (Batch.append earned201 earned202) (Batch.append earned203 earned204)) (Batch.append (Batch.append earned205 earned206) (Batch.append earned207 earned208)))) (Batch.append (Batch.append (Batch.append (Batch.append earned209 earned210) (Batch.append earned211 earned212)) (Batch.append (Batch.append earned213 earned214) (Batch.append earned215 earned216))) (Batch.append (Batch.append (Batch.append earned217 earned218) (Batch.append earned219 earned220)) (Batch.append (Batch.append earned221 earned222) (Batch.append earned223 earned224))))) (Batch.append (Batch.append (Batch.append (Batch.append (Batch.append earned225 earned226) (Batch.append earned227 earned228)) (Batch.append (Batch.append earned229 earned230) (Batch.append earned231 earned232))) (Batch.append (Batch.append (Batch.append earned233 earned234) (Batch.append earned235 earned236)) (Batch.append (Batch.append earned237 earned238) (Batch.append earned239 earned240)))) (Batch.append (Batch.append (Batch.append (Batch.append earned241 earned242) (Batch.append earned243 earned244)) (Batch.append (Batch.append earned245 earned246) (Batch.append earned247 earned248))) (Batch.append (Batch.append (Batch.append earned249 earned250) (Batch.append earned251 earned252)) (Batch.append (Batch.append earned253 earned254) (Batch.append earned255 earned256))))))))

end Track175.Interval.Exact
