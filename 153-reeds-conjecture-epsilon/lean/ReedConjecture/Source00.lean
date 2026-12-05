import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key0 : Flags.Key := .offer (.hermite .n0)
theorem row0_agrees : matchesRow row0 key0 = true := by decide +kernel
def key1 : Flags.Key := .offer (.hermite .n2)
theorem row1_agrees : matchesRow row1 key1 = true := by decide +kernel
def key2 : Flags.Key := .square 4 3 100 [38,1,15,-49,15,-49,0,-42,0,-22,0,-23,0,-23,0,0]
theorem row2_agrees : matchesRow row2 key2 = true := by decide +kernel
def key3 : Flags.Key := .square 4 12 100 [0,-35,35,0,35,0,50,1,-35,-50,0,-1,0,-1,1,0]
theorem row3_agrees : matchesRow row3 key3 = true := by decide +kernel
def key4 : Flags.Key := .square 4 12 100 [0,0,0,0,0,0,-71,0,0,71,0,0,0,0,0,0]
theorem row4_agrees : matchesRow row4 key4 = true := by decide +kernel
def key5 : Flags.Key := .hereditary (.pattern 4 0 32767) 16
theorem row5_agrees : matchesRow row5 key5 = true := by decide +kernel
def key6 : Flags.Key := .hereditary (.pattern 4 1 27583) 16
theorem row6_agrees : matchesRow row6 key6 = true := by decide +kernel
def key7 : Flags.Key := .hereditary (.pattern 4 7 555) 11
theorem row7_agrees : matchesRow row7 key7 = true := by decide +kernel
def key8 : Flags.Key := .hereditary (.pattern 4 63 32767) 10
theorem row8_agrees : matchesRow row8 key8 = true := by decide +kernel
def key9 : Flags.Key := .square 2 0 1000 [-10,47,-51,47,-314,247,-240,-51,-240,233,32,-11,-87,-11,194,-117,208,-87,208,712]
theorem row9_agrees : matchesRow row9 key9 = true := by decide +kernel
def key10 : Flags.Key := .square 4 3 1000 [-556,449,75,183,75,183,219,577,-55,-108,0,87,0,87,2,3]
theorem row10_agrees : matchesRow row10 key10 = true := by decide +kernel
def key11 : Flags.Key := .square 4 31 1000 [-419,-1,-1,24,-69,-174,-174,353,-69,-174,-174,353,-13,169,169,622]
theorem row11_agrees : matchesRow row11 key11 = true := by decide +kernel
def key12 : Flags.Key := .square 2 1 1000 [0,-63,587,63,0,0,84,-587,-84,0,0,52,-359,-52,0,0,-114,359,114,0]
theorem row12_agrees : matchesRow row12 key12 = true := by decide +kernel
def key13 : Flags.Key := .square 2 0 1000 [35,-137,447,-137,280,-200,27,447,27,-64,-117,106,120,106,-393,-91,-41,120,-41,-455]
theorem row13_agrees : matchesRow row13 key13 = true := by decide +kernel
def key14 : Flags.Key := .split (.pattern 4 63 59520) 35 false false false
theorem row14_agrees : matchesRow row14 key14 = true := by decide +kernel
def key15 : Flags.Key := .split (.pattern 4 7 33320) 12 false false false
theorem row15_agrees : matchesRow row15 key15 = true := by decide +kernel
def key16 : Flags.Key := .square 2 0 1000 [0,-153,209,153,0,0,-363,-209,363,0,0,142,263,-142,0,0,460,-263,-460,0]
theorem row16_agrees : matchesRow row16 key16 = true := by decide +kernel
def key17 : Flags.Key := .split (.pattern 4 63 65256) 50 false false false
theorem row17_agrees : matchesRow row17 key17 = true := by decide +kernel
def key18 : Flags.Key := .split (.pattern 4 31 64168) 50 false false false
theorem row18_agrees : matchesRow row18 key18 = true := by decide +kernel
def key19 : Flags.Key := .hereditary (.pattern 4 11 38655) 16
theorem row19_agrees : matchesRow row19 key19 = true := by decide +kernel
def key20 : Flags.Key := .square 2 1 1000 [-362,-8,413,-8,286,-273,-20,413,-20,-311,-12,-102,186,-102,371,-154,3,186,3,-146]
theorem row20_agrees : matchesRow row20 key20 = true := by decide +kernel
def key21 : Flags.Key := .split (.pattern 4 31 34944) 18 false false false
theorem row21_agrees : matchesRow row21 key21 = true := by decide +kernel
def key22 : Flags.Key := .split (.pattern 4 11 59624) 50 false false false
theorem row22_agrees : matchesRow row22 key22 = true := by decide +kernel
def key23 : Flags.Key := .square 0 0 1000 [-272,500,-788,237]
theorem row23_agrees : matchesRow row23 key23 = true := by decide +kernel
def key24 : Flags.Key := .square 2 1 1000 [-442,17,108,17,376,229,-102,108,-102,-208,-102,208,394,208,-262,-29,2,394,2,-216]
theorem row24_agrees : matchesRow row24 key24 = true := by decide +kernel
def key25 : Flags.Key := .hereditary (.pattern 4 3 8063) 12
theorem row25_agrees : matchesRow row25 key25 = true := by decide +kernel
def key26 : Flags.Key := .split (.degree 50 true) 65 false false false
theorem row26_agrees : matchesRow row26 key26 = true := by decide +kernel
def key27 : Flags.Key := .square 2 1 1000 [483,-77,-192,-77,-267,-201,31,-192,31,-286,160,120,-150,120,-537,-14,-171,-150,-171,199]
theorem row27_agrees : matchesRow row27 key27 = true := by decide +kernel
def key28 : Flags.Key := .square 2 1 1000 [-129,-171,200,-171,228,-108,159,200,159,-541,-194,153,289,153,-169,361,-38,289,-38,-153]
theorem row28_agrees : matchesRow row28 key28 = true := by decide +kernel
def key29 : Flags.Key := .square 2 1 1000 [-401,-39,383,-39,334,54,87,383,87,-182,-295,58,103,58,299,342,-12,103,-12,-242]
theorem row29_agrees : matchesRow row29 key29 = true := by decide +kernel
def key30 : Flags.Key := .hereditary (.pattern 4 31 46975) 14
theorem row30_agrees : matchesRow row30 key30 = true := by decide +kernel
def key31 : Flags.Key := .square 2 1 1000 [421,46,-204,46,-385,-54,-124,-204,-124,145,21,-104,-430,-104,-179,-88,16,-430,16,317]
theorem row31_agrees : matchesRow row31 key31 = true := by decide +kernel
def key32 : Flags.Key := .split (.pattern 4 31 65256) 50 false false false
theorem row32_agrees : matchesRow row32 key32 = true := by decide +kernel
def key33 : Flags.Key := .hereditary (.pattern 4 15 32727) 14
theorem row33_agrees : matchesRow row33 key33 = true := by decide +kernel
def key34 : Flags.Key := .split (.pattern 4 7 43688) 12 false false false
theorem row34_agrees : matchesRow row34 key34 = true := by decide +kernel
def key35 : Flags.Key := .hereditary (.pattern 4 11 27135) 16
theorem row35_agrees : matchesRow row35 key35 = true := by decide +kernel
def key36 : Flags.Key := .hereditary (.pattern 4 15 12031) 12
theorem row36_agrees : matchesRow row36 key36 = true := by decide +kernel
def key37 : Flags.Key := .hereditary (.pattern 4 7 10923) 10
theorem row37_agrees : matchesRow row37 key37 = true := by decide +kernel
def key38 : Flags.Key := .hereditary (.pattern 4 13 62911) 14
theorem row38_agrees : matchesRow row38 key38 = true := by decide +kernel
def key39 : Flags.Key := .hereditary (.pattern 4 15 28415) 14
theorem row39_agrees : matchesRow row39 key39 = true := by decide +kernel
def key40 : Flags.Key := .split (.pattern 4 31 43136) 18 false false false
theorem row40_agrees : matchesRow row40 key40 = true := by decide +kernel
def key41 : Flags.Key := .hereditary (.pattern 4 13 34783) 12
theorem row41_agrees : matchesRow row41 key41 = true := by decide +kernel
def key42 : Flags.Key := .hereditary (.pattern 4 15 11231) 12
theorem row42_agrees : matchesRow row42 key42 = true := by decide +kernel
def key43 : Flags.Key := .hereditary (.pattern 4 11 33279) 16
theorem row43_agrees : matchesRow row43 key43 = true := by decide +kernel
def key44 : Flags.Key := .split (.pattern 4 7 38782) 70 false false false
theorem row44_agrees : matchesRow row44 key44 = true := by decide +kernel
def key45 : Flags.Key := .split (.pattern 4 3 28414) 70 false false false
theorem row45_agrees : matchesRow row45 key45 = true := by decide +kernel
def key46 : Flags.Key := .hereditary (.pattern 4 31 28665) 10
theorem row46_agrees : matchesRow row46 key46 = true := by decide +kernel
def key47 : Flags.Key := .hereditary (.pattern 4 3 2623) 10
theorem row47_agrees : matchesRow row47 key47 = true := by decide +kernel
def key48 : Flags.Key := .hereditary (.pattern 4 1 60399) 16
theorem row48_agrees : matchesRow row48 key48 = true := by decide +kernel
def key49 : Flags.Key := .split (.pattern 4 13 2184) 7 false false false
theorem row49_agrees : matchesRow row49 key49 = true := by decide +kernel
def key50 : Flags.Key := .hereditary (.pattern 4 31 12287) 10
theorem row50_agrees : matchesRow row50 key50 = true := by decide +kernel
def key51 : Flags.Key := .hereditary (.pattern 4 0 8191) 16
theorem row51_agrees : matchesRow row51 key51 = true := by decide +kernel
def key52 : Flags.Key := .hereditary (.pattern 4 30 58207) 12
theorem row52_agrees : matchesRow row52 key52 = true := by decide +kernel
def key53 : Flags.Key := .hereditary (.pattern 4 13 34559) 12
theorem row53_agrees : matchesRow row53 key53 = true := by decide +kernel
def key54 : Flags.Key := .hereditary (.pattern 4 13 32511) 14
theorem row54_agrees : matchesRow row54 key54 = true := by decide +kernel
def key55 : Flags.Key := .hereditary (.pattern 4 12 64959) 14
theorem row55_agrees : matchesRow row55 key55 = true := by decide +kernel
def key56 : Flags.Key := .hereditary (.pattern 4 31 30719) 10
theorem row56_agrees : matchesRow row56 key56 = true := by decide +kernel
def key57 : Flags.Key := .hereditary (.pattern 4 7 17279) 12
theorem row57_agrees : matchesRow row57 key57 = true := by decide +kernel
def key58 : Flags.Key := .hereditary (.pattern 4 11 16127) 16
theorem row58_agrees : matchesRow row58 key58 = true := by decide +kernel
def key59 : Flags.Key := .split (.pattern 4 7 48872) 18 false false false
theorem row59_agrees : matchesRow row59 key59 = true := by decide +kernel
def key60 : Flags.Key := .hereditary (.pattern 4 15 38655) 14
theorem row60_agrees : matchesRow row60 key60 = true := by decide +kernel
def key61 : Flags.Key := .split (.pattern 4 63 61160) 50 false false false
theorem row61_agrees : matchesRow row61 key61 = true := by decide +kernel
def key62 : Flags.Key := .hereditary (.pattern 4 15 7167) 12
theorem row62_agrees : matchesRow row62 key62 = true := by decide +kernel
def key63 : Flags.Key := .hereditary (.pattern 4 30 64479) 16
theorem row63_agrees : matchesRow row63 key63 = true := by decide +kernel
end Reed.Bitmap
