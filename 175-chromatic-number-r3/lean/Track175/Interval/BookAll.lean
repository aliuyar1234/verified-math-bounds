module

public import Track175.Interval.Book
public import Track175.Interval.Samples.S00001
public import Track175.Interval.Samples.S00257
public import Track175.Interval.Samples.S00513
public import Track175.Interval.Samples.S00769
public import Track175.Interval.Samples.S01025
public import Track175.Interval.Samples.S01281
public import Track175.Interval.Samples.S01537
public import Track175.Interval.Samples.S01793
public import Track175.Interval.Samples.S02049
public import Track175.Interval.Samples.S02305
public import Track175.Interval.Samples.S02561
public import Track175.Interval.Samples.S02817
public import Track175.Interval.Samples.S03073
public import Track175.Interval.Samples.S03329
public import Track175.Interval.Samples.S03585
public import Track175.Interval.Samples.S03841
public import Track175.Interval.Samples.S04097
public import Track175.Interval.Samples.S04353
public import Track175.Interval.Samples.S04609
public import Track175.Interval.Samples.S04865
public import Track175.Interval.Samples.S05121
public import Track175.Interval.Samples.S05377
public import Track175.Interval.Samples.S05633
public import Track175.Interval.Samples.S05889
public import Track175.Interval.Samples.S06145
public import Track175.Interval.Samples.S06401
public import Track175.Interval.Samples.S06657
public import Track175.Interval.Samples.S06913
public import Track175.Interval.Samples.S07169
public import Track175.Interval.Samples.S07425
public import Track175.Interval.Samples.S07681
public import Track175.Interval.Samples.S07937
public import Track175.Interval.Samples.S08193
public import Track175.Interval.Samples.S08449
public import Track175.Interval.Samples.S08705
public import Track175.Interval.Samples.S08961
public import Track175.Interval.Samples.S09217
public import Track175.Interval.Samples.S09473
public import Track175.Interval.Samples.S09729
public import Track175.Interval.Samples.S09985
public import Track175.Interval.Samples.S10241
public import Track175.Interval.Samples.S10497
public import Track175.Interval.Samples.S10753
public import Track175.Interval.Samples.S11009
public import Track175.Interval.Samples.S11265
public import Track175.Interval.Samples.S11521
public import Track175.Interval.Samples.S11777
public import Track175.Interval.Samples.S12033
public import Track175.Interval.Samples.S12289
public import Track175.Interval.Samples.S12545
public import Track175.Interval.Samples.S12801
public import Track175.Interval.Samples.S13057
public import Track175.Interval.Samples.S13313
public import Track175.Interval.Samples.S13569
public import Track175.Interval.Samples.S13825
public import Track175.Interval.Samples.S14081
public import Track175.Interval.Samples.S14337
public import Track175.Interval.Samples.S14593
public import Track175.Interval.Samples.S14849
public import Track175.Interval.Samples.S15105
public import Track175.Interval.Samples.S15361
public import Track175.Interval.Samples.S15617
public import Track175.Interval.Samples.S15873
public import Track175.Interval.Samples.S16129
public import Track175.Interval.Samples.S16385
public import Track175.Interval.Samples.S16641
public import Track175.Interval.Samples.S16897
public import Track175.Interval.Samples.S17153
public import Track175.Interval.Samples.S17409
public import Track175.Interval.Samples.S17665
public import Track175.Interval.Samples.S17921
public import Track175.Interval.Samples.S18177
public import Track175.Interval.Samples.S18433
public import Track175.Interval.Samples.S18689
public import Track175.Interval.Samples.S18945
public import Track175.Interval.Samples.S19201
public import Track175.Interval.Samples.S19457
public import Track175.Interval.Samples.S19713
public import Track175.Interval.Samples.S19969
public import Track175.Interval.Samples.S20225
public import Track175.Interval.Samples.S20481
public import Track175.Interval.Samples.S20737
public import Track175.Interval.Samples.S20993
public import Track175.Interval.Samples.S21249
public import Track175.Interval.Samples.S21505
public import Track175.Interval.Samples.S21761
public import Track175.Interval.Samples.S22017
public import Track175.Interval.Samples.S22273
public import Track175.Interval.Samples.S22529
public import Track175.Interval.Samples.S22785
public import Track175.Interval.Samples.S23041
public import Track175.Interval.Samples.S23297
public import Track175.Interval.Samples.S23553
public import Track175.Interval.Samples.S23809
public import Track175.Interval.Samples.S24065
public import Track175.Interval.Samples.S24321
public import Track175.Interval.Samples.S24577
public import Track175.Interval.Samples.S24833
public import Track175.Interval.Samples.S25089
public import Track175.Interval.Samples.S25345
public import Track175.Interval.Samples.S25601
public import Track175.Interval.Samples.S25857
public import Track175.Interval.Samples.S26113
public import Track175.Interval.Samples.S26369
public import Track175.Interval.Samples.S26625
public import Track175.Interval.Samples.S26881
public import Track175.Interval.Samples.S27137

@[expose] public section

namespace Track175.Interval.Grid
open Words Exact
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem span1n256 : Block 1 256 (assemble samples1) :=
  of_batch verified1 (by decide +kernel)

private theorem span257n256 : Block 257 256 (assemble samples257) :=
  of_batch verified257 (by decide +kernel)

private theorem span513n256 : Block 513 256 (assemble samples513) :=
  of_batch verified513 (by decide +kernel)

def word257n512 := (assemble samples257) + B^256*(assemble samples513)
theorem span257n512 : Block 257 512 word257n512 := join span257n256 span513n256

def word1n768 := (assemble samples1) + B^256*word257n512
theorem span1n768 : Block 1 768 word1n768 := join span1n256 span257n512

private theorem span769n256 : Block 769 256 (assemble samples769) :=
  of_batch verified769 (by decide +kernel)

private theorem span1025n256 : Block 1025 256 (assemble samples1025) :=
  of_batch verified1025 (by decide +kernel)

private theorem span1281n256 : Block 1281 256 (assemble samples1281) :=
  of_batch verified1281 (by decide +kernel)

def word1025n512 := (assemble samples1025) + B^256*(assemble samples1281)
theorem span1025n512 : Block 1025 512 word1025n512 := join span1025n256 span1281n256

def word769n768 := (assemble samples769) + B^256*word1025n512
theorem span769n768 : Block 769 768 word769n768 := join span769n256 span1025n512

def word1n1536 := word1n768 + B^768*word769n768
theorem span1n1536 : Block 1 1536 word1n1536 := join span1n768 span769n768

private theorem span1537n256 : Block 1537 256 (assemble samples1537) :=
  of_batch verified1537 (by decide +kernel)

private theorem span1793n256 : Block 1793 256 (assemble samples1793) :=
  of_batch verified1793 (by decide +kernel)

private theorem span2049n256 : Block 2049 256 (assemble samples2049) :=
  of_batch verified2049 (by decide +kernel)

def word1793n512 := (assemble samples1793) + B^256*(assemble samples2049)
theorem span1793n512 : Block 1793 512 word1793n512 := join span1793n256 span2049n256

def word1537n768 := (assemble samples1537) + B^256*word1793n512
theorem span1537n768 : Block 1537 768 word1537n768 := join span1537n256 span1793n512

private theorem span2305n256 : Block 2305 256 (assemble samples2305) :=
  of_batch verified2305 (by decide +kernel)

private theorem span2561n256 : Block 2561 256 (assemble samples2561) :=
  of_batch verified2561 (by decide +kernel)

def word2305n512 := (assemble samples2305) + B^256*(assemble samples2561)
theorem span2305n512 : Block 2305 512 word2305n512 := join span2305n256 span2561n256

private theorem span2817n256 : Block 2817 256 (assemble samples2817) :=
  of_batch verified2817 (by decide +kernel)

private theorem span3073n256 : Block 3073 256 (assemble samples3073) :=
  of_batch verified3073 (by decide +kernel)

def word2817n512 := (assemble samples2817) + B^256*(assemble samples3073)
theorem span2817n512 : Block 2817 512 word2817n512 := join span2817n256 span3073n256

def word2305n1024 := word2305n512 + B^512*word2817n512
theorem span2305n1024 : Block 2305 1024 word2305n1024 := join span2305n512 span2817n512

def word1537n1792 := word1537n768 + B^768*word2305n1024
theorem span1537n1792 : Block 1537 1792 word1537n1792 := join span1537n768 span2305n1024

def word1n3328 := word1n1536 + B^1536*word1537n1792
theorem span1n3328 : Block 1 3328 word1n3328 := join span1n1536 span1537n1792

private theorem span3329n256 : Block 3329 256 (assemble samples3329) :=
  of_batch verified3329 (by decide +kernel)

private theorem span3585n256 : Block 3585 256 (assemble samples3585) :=
  of_batch verified3585 (by decide +kernel)

private theorem span3841n256 : Block 3841 256 (assemble samples3841) :=
  of_batch verified3841 (by decide +kernel)

def word3585n512 := (assemble samples3585) + B^256*(assemble samples3841)
theorem span3585n512 : Block 3585 512 word3585n512 := join span3585n256 span3841n256

def word3329n768 := (assemble samples3329) + B^256*word3585n512
theorem span3329n768 : Block 3329 768 word3329n768 := join span3329n256 span3585n512

private theorem span4097n256 : Block 4097 256 (assemble samples4097) :=
  of_batch verified4097 (by decide +kernel)

private theorem span4353n256 : Block 4353 256 (assemble samples4353) :=
  of_batch verified4353 (by decide +kernel)

private theorem span4609n256 : Block 4609 256 (assemble samples4609) :=
  of_batch verified4609 (by decide +kernel)

def word4353n512 := (assemble samples4353) + B^256*(assemble samples4609)
theorem span4353n512 : Block 4353 512 word4353n512 := join span4353n256 span4609n256

def word4097n768 := (assemble samples4097) + B^256*word4353n512
theorem span4097n768 : Block 4097 768 word4097n768 := join span4097n256 span4353n512

def word3329n1536 := word3329n768 + B^768*word4097n768
theorem span3329n1536 : Block 3329 1536 word3329n1536 := join span3329n768 span4097n768

private theorem span4865n256 : Block 4865 256 (assemble samples4865) :=
  of_batch verified4865 (by decide +kernel)

private theorem span5121n256 : Block 5121 256 (assemble samples5121) :=
  of_batch verified5121 (by decide +kernel)

private theorem span5377n256 : Block 5377 256 (assemble samples5377) :=
  of_batch verified5377 (by decide +kernel)

def word5121n512 := (assemble samples5121) + B^256*(assemble samples5377)
theorem span5121n512 : Block 5121 512 word5121n512 := join span5121n256 span5377n256

def word4865n768 := (assemble samples4865) + B^256*word5121n512
theorem span4865n768 : Block 4865 768 word4865n768 := join span4865n256 span5121n512

private theorem span5633n256 : Block 5633 256 (assemble samples5633) :=
  of_batch verified5633 (by decide +kernel)

private theorem span5889n256 : Block 5889 256 (assemble samples5889) :=
  of_batch verified5889 (by decide +kernel)

def word5633n512 := (assemble samples5633) + B^256*(assemble samples5889)
theorem span5633n512 : Block 5633 512 word5633n512 := join span5633n256 span5889n256

private theorem span6145n256 : Block 6145 256 (assemble samples6145) :=
  of_batch verified6145 (by decide +kernel)

private theorem span6401n256 : Block 6401 256 (assemble samples6401) :=
  of_batch verified6401 (by decide +kernel)

def word6145n512 := (assemble samples6145) + B^256*(assemble samples6401)
theorem span6145n512 : Block 6145 512 word6145n512 := join span6145n256 span6401n256

def word5633n1024 := word5633n512 + B^512*word6145n512
theorem span5633n1024 : Block 5633 1024 word5633n1024 := join span5633n512 span6145n512

def word4865n1792 := word4865n768 + B^768*word5633n1024
theorem span4865n1792 : Block 4865 1792 word4865n1792 := join span4865n768 span5633n1024

def word3329n3328 := word3329n1536 + B^1536*word4865n1792
theorem span3329n3328 : Block 3329 3328 word3329n3328 := join span3329n1536 span4865n1792

def word1n6656 := word1n3328 + B^3328*word3329n3328
theorem span1n6656 : Block 1 6656 word1n6656 := join span1n3328 span3329n3328

private theorem span6657n256 : Block 6657 256 (assemble samples6657) :=
  of_batch verified6657 (by decide +kernel)

private theorem span6913n256 : Block 6913 256 (assemble samples6913) :=
  of_batch verified6913 (by decide +kernel)

private theorem span7169n256 : Block 7169 256 (assemble samples7169) :=
  of_batch verified7169 (by decide +kernel)

def word6913n512 := (assemble samples6913) + B^256*(assemble samples7169)
theorem span6913n512 : Block 6913 512 word6913n512 := join span6913n256 span7169n256

def word6657n768 := (assemble samples6657) + B^256*word6913n512
theorem span6657n768 : Block 6657 768 word6657n768 := join span6657n256 span6913n512

private theorem span7425n256 : Block 7425 256 (assemble samples7425) :=
  of_batch verified7425 (by decide +kernel)

private theorem span7681n256 : Block 7681 256 (assemble samples7681) :=
  of_batch verified7681 (by decide +kernel)

private theorem span7937n256 : Block 7937 256 (assemble samples7937) :=
  of_batch verified7937 (by decide +kernel)

def word7681n512 := (assemble samples7681) + B^256*(assemble samples7937)
theorem span7681n512 : Block 7681 512 word7681n512 := join span7681n256 span7937n256

def word7425n768 := (assemble samples7425) + B^256*word7681n512
theorem span7425n768 : Block 7425 768 word7425n768 := join span7425n256 span7681n512

def word6657n1536 := word6657n768 + B^768*word7425n768
theorem span6657n1536 : Block 6657 1536 word6657n1536 := join span6657n768 span7425n768

private theorem span8193n256 : Block 8193 256 (assemble samples8193) :=
  of_batch verified8193 (by decide +kernel)

private theorem span8449n256 : Block 8449 256 (assemble samples8449) :=
  of_batch verified8449 (by decide +kernel)

private theorem span8705n256 : Block 8705 256 (assemble samples8705) :=
  of_batch verified8705 (by decide +kernel)

def word8449n512 := (assemble samples8449) + B^256*(assemble samples8705)
theorem span8449n512 : Block 8449 512 word8449n512 := join span8449n256 span8705n256

def word8193n768 := (assemble samples8193) + B^256*word8449n512
theorem span8193n768 : Block 8193 768 word8193n768 := join span8193n256 span8449n512

private theorem span8961n256 : Block 8961 256 (assemble samples8961) :=
  of_batch verified8961 (by decide +kernel)

private theorem span9217n256 : Block 9217 256 (assemble samples9217) :=
  of_batch verified9217 (by decide +kernel)

def word8961n512 := (assemble samples8961) + B^256*(assemble samples9217)
theorem span8961n512 : Block 8961 512 word8961n512 := join span8961n256 span9217n256

private theorem span9473n256 : Block 9473 256 (assemble samples9473) :=
  of_batch verified9473 (by decide +kernel)

private theorem span9729n256 : Block 9729 256 (assemble samples9729) :=
  of_batch verified9729 (by decide +kernel)

def word9473n512 := (assemble samples9473) + B^256*(assemble samples9729)
theorem span9473n512 : Block 9473 512 word9473n512 := join span9473n256 span9729n256

def word8961n1024 := word8961n512 + B^512*word9473n512
theorem span8961n1024 : Block 8961 1024 word8961n1024 := join span8961n512 span9473n512

def word8193n1792 := word8193n768 + B^768*word8961n1024
theorem span8193n1792 : Block 8193 1792 word8193n1792 := join span8193n768 span8961n1024

def word6657n3328 := word6657n1536 + B^1536*word8193n1792
theorem span6657n3328 : Block 6657 3328 word6657n3328 := join span6657n1536 span8193n1792

private theorem span9985n256 : Block 9985 256 (assemble samples9985) :=
  of_batch verified9985 (by decide +kernel)

private theorem span10241n256 : Block 10241 256 (assemble samples10241) :=
  of_batch verified10241 (by decide +kernel)

private theorem span10497n256 : Block 10497 256 (assemble samples10497) :=
  of_batch verified10497 (by decide +kernel)

def word10241n512 := (assemble samples10241) + B^256*(assemble samples10497)
theorem span10241n512 : Block 10241 512 word10241n512 := join span10241n256 span10497n256

def word9985n768 := (assemble samples9985) + B^256*word10241n512
theorem span9985n768 : Block 9985 768 word9985n768 := join span9985n256 span10241n512

private theorem span10753n256 : Block 10753 256 (assemble samples10753) :=
  of_batch verified10753 (by decide +kernel)

private theorem span11009n256 : Block 11009 256 (assemble samples11009) :=
  of_batch verified11009 (by decide +kernel)

def word10753n512 := (assemble samples10753) + B^256*(assemble samples11009)
theorem span10753n512 : Block 10753 512 word10753n512 := join span10753n256 span11009n256

private theorem span11265n256 : Block 11265 256 (assemble samples11265) :=
  of_batch verified11265 (by decide +kernel)

private theorem span11521n256 : Block 11521 256 (assemble samples11521) :=
  of_batch verified11521 (by decide +kernel)

def word11265n512 := (assemble samples11265) + B^256*(assemble samples11521)
theorem span11265n512 : Block 11265 512 word11265n512 := join span11265n256 span11521n256

def word10753n1024 := word10753n512 + B^512*word11265n512
theorem span10753n1024 : Block 10753 1024 word10753n1024 := join span10753n512 span11265n512

def word9985n1792 := word9985n768 + B^768*word10753n1024
theorem span9985n1792 : Block 9985 1792 word9985n1792 := join span9985n768 span10753n1024

private theorem span11777n256 : Block 11777 256 (assemble samples11777) :=
  of_batch verified11777 (by decide +kernel)

private theorem span12033n256 : Block 12033 256 (assemble samples12033) :=
  of_batch verified12033 (by decide +kernel)

private theorem span12289n256 : Block 12289 256 (assemble samples12289) :=
  of_batch verified12289 (by decide +kernel)

def word12033n512 := (assemble samples12033) + B^256*(assemble samples12289)
theorem span12033n512 : Block 12033 512 word12033n512 := join span12033n256 span12289n256

def word11777n768 := (assemble samples11777) + B^256*word12033n512
theorem span11777n768 : Block 11777 768 word11777n768 := join span11777n256 span12033n512

private theorem span12545n256 : Block 12545 256 (assemble samples12545) :=
  of_batch verified12545 (by decide +kernel)

private theorem span12801n256 : Block 12801 256 (assemble samples12801) :=
  of_batch verified12801 (by decide +kernel)

def word12545n512 := (assemble samples12545) + B^256*(assemble samples12801)
theorem span12545n512 : Block 12545 512 word12545n512 := join span12545n256 span12801n256

private theorem span13057n256 : Block 13057 256 (assemble samples13057) :=
  of_batch verified13057 (by decide +kernel)

private theorem span13313n256 : Block 13313 256 (assemble samples13313) :=
  of_batch verified13313 (by decide +kernel)

def word13057n512 := (assemble samples13057) + B^256*(assemble samples13313)
theorem span13057n512 : Block 13057 512 word13057n512 := join span13057n256 span13313n256

def word12545n1024 := word12545n512 + B^512*word13057n512
theorem span12545n1024 : Block 12545 1024 word12545n1024 := join span12545n512 span13057n512

def word11777n1792 := word11777n768 + B^768*word12545n1024
theorem span11777n1792 : Block 11777 1792 word11777n1792 := join span11777n768 span12545n1024

def word9985n3584 := word9985n1792 + B^1792*word11777n1792
theorem span9985n3584 : Block 9985 3584 word9985n3584 := join span9985n1792 span11777n1792

def word6657n6912 := word6657n3328 + B^3328*word9985n3584
theorem span6657n6912 : Block 6657 6912 word6657n6912 := join span6657n3328 span9985n3584

def word1n13568 := word1n6656 + B^6656*word6657n6912
theorem span1n13568 : Block 1 13568 word1n13568 := join span1n6656 span6657n6912

private theorem span13569n256 : Block 13569 256 (assemble samples13569) :=
  of_batch verified13569 (by decide +kernel)

private theorem span13825n256 : Block 13825 256 (assemble samples13825) :=
  of_batch verified13825 (by decide +kernel)

private theorem span14081n256 : Block 14081 256 (assemble samples14081) :=
  of_batch verified14081 (by decide +kernel)

def word13825n512 := (assemble samples13825) + B^256*(assemble samples14081)
theorem span13825n512 : Block 13825 512 word13825n512 := join span13825n256 span14081n256

def word13569n768 := (assemble samples13569) + B^256*word13825n512
theorem span13569n768 : Block 13569 768 word13569n768 := join span13569n256 span13825n512

private theorem span14337n256 : Block 14337 256 (assemble samples14337) :=
  of_batch verified14337 (by decide +kernel)

private theorem span14593n256 : Block 14593 256 (assemble samples14593) :=
  of_batch verified14593 (by decide +kernel)

private theorem span14849n256 : Block 14849 256 (assemble samples14849) :=
  of_batch verified14849 (by decide +kernel)

def word14593n512 := (assemble samples14593) + B^256*(assemble samples14849)
theorem span14593n512 : Block 14593 512 word14593n512 := join span14593n256 span14849n256

def word14337n768 := (assemble samples14337) + B^256*word14593n512
theorem span14337n768 : Block 14337 768 word14337n768 := join span14337n256 span14593n512

def word13569n1536 := word13569n768 + B^768*word14337n768
theorem span13569n1536 : Block 13569 1536 word13569n1536 := join span13569n768 span14337n768

private theorem span15105n256 : Block 15105 256 (assemble samples15105) :=
  of_batch verified15105 (by decide +kernel)

private theorem span15361n256 : Block 15361 256 (assemble samples15361) :=
  of_batch verified15361 (by decide +kernel)

private theorem span15617n256 : Block 15617 256 (assemble samples15617) :=
  of_batch verified15617 (by decide +kernel)

def word15361n512 := (assemble samples15361) + B^256*(assemble samples15617)
theorem span15361n512 : Block 15361 512 word15361n512 := join span15361n256 span15617n256

def word15105n768 := (assemble samples15105) + B^256*word15361n512
theorem span15105n768 : Block 15105 768 word15105n768 := join span15105n256 span15361n512

private theorem span15873n256 : Block 15873 256 (assemble samples15873) :=
  of_batch verified15873 (by decide +kernel)

private theorem span16129n256 : Block 16129 256 (assemble samples16129) :=
  of_batch verified16129 (by decide +kernel)

def word15873n512 := (assemble samples15873) + B^256*(assemble samples16129)
theorem span15873n512 : Block 15873 512 word15873n512 := join span15873n256 span16129n256

private theorem span16385n256 : Block 16385 256 (assemble samples16385) :=
  of_batch verified16385 (by decide +kernel)

private theorem span16641n256 : Block 16641 256 (assemble samples16641) :=
  of_batch verified16641 (by decide +kernel)

def word16385n512 := (assemble samples16385) + B^256*(assemble samples16641)
theorem span16385n512 : Block 16385 512 word16385n512 := join span16385n256 span16641n256

def word15873n1024 := word15873n512 + B^512*word16385n512
theorem span15873n1024 : Block 15873 1024 word15873n1024 := join span15873n512 span16385n512

def word15105n1792 := word15105n768 + B^768*word15873n1024
theorem span15105n1792 : Block 15105 1792 word15105n1792 := join span15105n768 span15873n1024

def word13569n3328 := word13569n1536 + B^1536*word15105n1792
theorem span13569n3328 : Block 13569 3328 word13569n3328 := join span13569n1536 span15105n1792

private theorem span16897n256 : Block 16897 256 (assemble samples16897) :=
  of_batch verified16897 (by decide +kernel)

private theorem span17153n256 : Block 17153 256 (assemble samples17153) :=
  of_batch verified17153 (by decide +kernel)

private theorem span17409n256 : Block 17409 256 (assemble samples17409) :=
  of_batch verified17409 (by decide +kernel)

def word17153n512 := (assemble samples17153) + B^256*(assemble samples17409)
theorem span17153n512 : Block 17153 512 word17153n512 := join span17153n256 span17409n256

def word16897n768 := (assemble samples16897) + B^256*word17153n512
theorem span16897n768 : Block 16897 768 word16897n768 := join span16897n256 span17153n512

private theorem span17665n256 : Block 17665 256 (assemble samples17665) :=
  of_batch verified17665 (by decide +kernel)

private theorem span17921n256 : Block 17921 256 (assemble samples17921) :=
  of_batch verified17921 (by decide +kernel)

def word17665n512 := (assemble samples17665) + B^256*(assemble samples17921)
theorem span17665n512 : Block 17665 512 word17665n512 := join span17665n256 span17921n256

private theorem span18177n256 : Block 18177 256 (assemble samples18177) :=
  of_batch verified18177 (by decide +kernel)

private theorem span18433n256 : Block 18433 256 (assemble samples18433) :=
  of_batch verified18433 (by decide +kernel)

def word18177n512 := (assemble samples18177) + B^256*(assemble samples18433)
theorem span18177n512 : Block 18177 512 word18177n512 := join span18177n256 span18433n256

def word17665n1024 := word17665n512 + B^512*word18177n512
theorem span17665n1024 : Block 17665 1024 word17665n1024 := join span17665n512 span18177n512

def word16897n1792 := word16897n768 + B^768*word17665n1024
theorem span16897n1792 : Block 16897 1792 word16897n1792 := join span16897n768 span17665n1024

private theorem span18689n256 : Block 18689 256 (assemble samples18689) :=
  of_batch verified18689 (by decide +kernel)

private theorem span18945n256 : Block 18945 256 (assemble samples18945) :=
  of_batch verified18945 (by decide +kernel)

private theorem span19201n256 : Block 19201 256 (assemble samples19201) :=
  of_batch verified19201 (by decide +kernel)

def word18945n512 := (assemble samples18945) + B^256*(assemble samples19201)
theorem span18945n512 : Block 18945 512 word18945n512 := join span18945n256 span19201n256

def word18689n768 := (assemble samples18689) + B^256*word18945n512
theorem span18689n768 : Block 18689 768 word18689n768 := join span18689n256 span18945n512

private theorem span19457n256 : Block 19457 256 (assemble samples19457) :=
  of_batch verified19457 (by decide +kernel)

private theorem span19713n256 : Block 19713 256 (assemble samples19713) :=
  of_batch verified19713 (by decide +kernel)

def word19457n512 := (assemble samples19457) + B^256*(assemble samples19713)
theorem span19457n512 : Block 19457 512 word19457n512 := join span19457n256 span19713n256

private theorem span19969n256 : Block 19969 256 (assemble samples19969) :=
  of_batch verified19969 (by decide +kernel)

private theorem span20225n256 : Block 20225 256 (assemble samples20225) :=
  of_batch verified20225 (by decide +kernel)

def word19969n512 := (assemble samples19969) + B^256*(assemble samples20225)
theorem span19969n512 : Block 19969 512 word19969n512 := join span19969n256 span20225n256

def word19457n1024 := word19457n512 + B^512*word19969n512
theorem span19457n1024 : Block 19457 1024 word19457n1024 := join span19457n512 span19969n512

def word18689n1792 := word18689n768 + B^768*word19457n1024
theorem span18689n1792 : Block 18689 1792 word18689n1792 := join span18689n768 span19457n1024

def word16897n3584 := word16897n1792 + B^1792*word18689n1792
theorem span16897n3584 : Block 16897 3584 word16897n3584 := join span16897n1792 span18689n1792

def word13569n6912 := word13569n3328 + B^3328*word16897n3584
theorem span13569n6912 : Block 13569 6912 word13569n6912 := join span13569n3328 span16897n3584

private theorem span20481n256 : Block 20481 256 (assemble samples20481) :=
  of_batch verified20481 (by decide +kernel)

private theorem span20737n256 : Block 20737 256 (assemble samples20737) :=
  of_batch verified20737 (by decide +kernel)

private theorem span20993n256 : Block 20993 256 (assemble samples20993) :=
  of_batch verified20993 (by decide +kernel)

def word20737n512 := (assemble samples20737) + B^256*(assemble samples20993)
theorem span20737n512 : Block 20737 512 word20737n512 := join span20737n256 span20993n256

def word20481n768 := (assemble samples20481) + B^256*word20737n512
theorem span20481n768 : Block 20481 768 word20481n768 := join span20481n256 span20737n512

private theorem span21249n256 : Block 21249 256 (assemble samples21249) :=
  of_batch verified21249 (by decide +kernel)

private theorem span21505n256 : Block 21505 256 (assemble samples21505) :=
  of_batch verified21505 (by decide +kernel)

private theorem span21761n256 : Block 21761 256 (assemble samples21761) :=
  of_batch verified21761 (by decide +kernel)

def word21505n512 := (assemble samples21505) + B^256*(assemble samples21761)
theorem span21505n512 : Block 21505 512 word21505n512 := join span21505n256 span21761n256

def word21249n768 := (assemble samples21249) + B^256*word21505n512
theorem span21249n768 : Block 21249 768 word21249n768 := join span21249n256 span21505n512

def word20481n1536 := word20481n768 + B^768*word21249n768
theorem span20481n1536 : Block 20481 1536 word20481n1536 := join span20481n768 span21249n768

private theorem span22017n256 : Block 22017 256 (assemble samples22017) :=
  of_batch verified22017 (by decide +kernel)

private theorem span22273n256 : Block 22273 256 (assemble samples22273) :=
  of_batch verified22273 (by decide +kernel)

private theorem span22529n256 : Block 22529 256 (assemble samples22529) :=
  of_batch verified22529 (by decide +kernel)

def word22273n512 := (assemble samples22273) + B^256*(assemble samples22529)
theorem span22273n512 : Block 22273 512 word22273n512 := join span22273n256 span22529n256

def word22017n768 := (assemble samples22017) + B^256*word22273n512
theorem span22017n768 : Block 22017 768 word22017n768 := join span22017n256 span22273n512

private theorem span22785n256 : Block 22785 256 (assemble samples22785) :=
  of_batch verified22785 (by decide +kernel)

private theorem span23041n256 : Block 23041 256 (assemble samples23041) :=
  of_batch verified23041 (by decide +kernel)

def word22785n512 := (assemble samples22785) + B^256*(assemble samples23041)
theorem span22785n512 : Block 22785 512 word22785n512 := join span22785n256 span23041n256

private theorem span23297n256 : Block 23297 256 (assemble samples23297) :=
  of_batch verified23297 (by decide +kernel)

private theorem span23553n256 : Block 23553 256 (assemble samples23553) :=
  of_batch verified23553 (by decide +kernel)

def word23297n512 := (assemble samples23297) + B^256*(assemble samples23553)
theorem span23297n512 : Block 23297 512 word23297n512 := join span23297n256 span23553n256

def word22785n1024 := word22785n512 + B^512*word23297n512
theorem span22785n1024 : Block 22785 1024 word22785n1024 := join span22785n512 span23297n512

def word22017n1792 := word22017n768 + B^768*word22785n1024
theorem span22017n1792 : Block 22017 1792 word22017n1792 := join span22017n768 span22785n1024

def word20481n3328 := word20481n1536 + B^1536*word22017n1792
theorem span20481n3328 : Block 20481 3328 word20481n3328 := join span20481n1536 span22017n1792

private theorem span23809n256 : Block 23809 256 (assemble samples23809) :=
  of_batch verified23809 (by decide +kernel)

private theorem span24065n256 : Block 24065 256 (assemble samples24065) :=
  of_batch verified24065 (by decide +kernel)

private theorem span24321n256 : Block 24321 256 (assemble samples24321) :=
  of_batch verified24321 (by decide +kernel)

def word24065n512 := (assemble samples24065) + B^256*(assemble samples24321)
theorem span24065n512 : Block 24065 512 word24065n512 := join span24065n256 span24321n256

def word23809n768 := (assemble samples23809) + B^256*word24065n512
theorem span23809n768 : Block 23809 768 word23809n768 := join span23809n256 span24065n512

private theorem span24577n256 : Block 24577 256 (assemble samples24577) :=
  of_batch verified24577 (by decide +kernel)

private theorem span24833n256 : Block 24833 256 (assemble samples24833) :=
  of_batch verified24833 (by decide +kernel)

def word24577n512 := (assemble samples24577) + B^256*(assemble samples24833)
theorem span24577n512 : Block 24577 512 word24577n512 := join span24577n256 span24833n256

private theorem span25089n256 : Block 25089 256 (assemble samples25089) :=
  of_batch verified25089 (by decide +kernel)

private theorem span25345n256 : Block 25345 256 (assemble samples25345) :=
  of_batch verified25345 (by decide +kernel)

def word25089n512 := (assemble samples25089) + B^256*(assemble samples25345)
theorem span25089n512 : Block 25089 512 word25089n512 := join span25089n256 span25345n256

def word24577n1024 := word24577n512 + B^512*word25089n512
theorem span24577n1024 : Block 24577 1024 word24577n1024 := join span24577n512 span25089n512

def word23809n1792 := word23809n768 + B^768*word24577n1024
theorem span23809n1792 : Block 23809 1792 word23809n1792 := join span23809n768 span24577n1024

private theorem span25601n256 : Block 25601 256 (assemble samples25601) :=
  of_batch verified25601 (by decide +kernel)

private theorem span25857n256 : Block 25857 256 (assemble samples25857) :=
  of_batch verified25857 (by decide +kernel)

private theorem span26113n256 : Block 26113 256 (assemble samples26113) :=
  of_batch verified26113 (by decide +kernel)

def word25857n512 := (assemble samples25857) + B^256*(assemble samples26113)
theorem span25857n512 : Block 25857 512 word25857n512 := join span25857n256 span26113n256

def word25601n768 := (assemble samples25601) + B^256*word25857n512
theorem span25601n768 : Block 25601 768 word25601n768 := join span25601n256 span25857n512

private theorem span26369n256 : Block 26369 256 (assemble samples26369) :=
  of_batch verified26369 (by decide +kernel)

private theorem span26625n256 : Block 26625 256 (assemble samples26625) :=
  of_batch verified26625 (by decide +kernel)

def word26369n512 := (assemble samples26369) + B^256*(assemble samples26625)
theorem span26369n512 : Block 26369 512 word26369n512 := join span26369n256 span26625n256

private theorem span26881n256 : Block 26881 256 (assemble samples26881) :=
  of_batch verified26881 (by decide +kernel)

private theorem span27137n111 : Block 27137 111 (assemble samples27137) :=
  of_batch verified27137 (by decide +kernel)

def word26881n367 := (assemble samples26881) + B^256*(assemble samples27137)
theorem span26881n367 : Block 26881 367 word26881n367 := join span26881n256 span27137n111

def word26369n879 := word26369n512 + B^512*word26881n367
theorem span26369n879 : Block 26369 879 word26369n879 := join span26369n512 span26881n367

def word25601n1647 := word25601n768 + B^768*word26369n879
theorem span25601n1647 : Block 25601 1647 word25601n1647 := join span25601n768 span26369n879

def word23809n3439 := word23809n1792 + B^1792*word25601n1647
theorem span23809n3439 : Block 23809 3439 word23809n3439 := join span23809n1792 span25601n1647

def word20481n6767 := word20481n3328 + B^3328*word23809n3439
theorem span20481n6767 : Block 20481 6767 word20481n6767 := join span20481n3328 span23809n3439

def word13569n13679 := word13569n6912 + B^6912*word20481n6767
theorem span13569n13679 : Block 13569 13679 word13569n13679 := join span13569n6912 span20481n6767

def word1n27247 := word1n13568 + B^13568*word13569n13679
theorem span1n27247 : Block 1 27247 word1n27247 := join span1n13568 span13569n13679

end Track175.Interval.Grid
