import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key832 : Flags.Key := .hereditary (.pattern 4 63 27071) 8
theorem row832_agrees : matchesRow row832 key832 = true := by decide +kernel
def key833 : Flags.Key := .hereditary (.pattern 4 15 11199) 10
theorem row833_agrees : matchesRow row833 key833 = true := by decide +kernel
def key834 : Flags.Key := .hereditary (.pattern 4 3 10795) 8
theorem row834_agrees : matchesRow row834 key834 = true := by decide +kernel
def key835 : Flags.Key := .hereditary (.pattern 4 13 13307) 10
theorem row835_agrees : matchesRow row835 key835 = true := by decide +kernel
def key836 : Flags.Key := .hereditary (.pattern 4 12 2811) 8
theorem row836_agrees : matchesRow row836 key836 = true := by decide +kernel
def key837 : Flags.Key := .hereditary (.pattern 4 13 63407) 12
theorem row837_agrees : matchesRow row837 key837 = true := by decide +kernel
def key838 : Flags.Key := .hereditary (.pattern 4 15 57015) 12
theorem row838_agrees : matchesRow row838 key838 = true := by decide +kernel
def key839 : Flags.Key := .hereditary (.pattern 4 7 37759) 10
theorem row839_agrees : matchesRow row839 key839 = true := by decide +kernel
def key840 : Flags.Key := .hereditary (.pattern 4 12 2815) 10
theorem row840_agrees : matchesRow row840 key840 = true := by decide +kernel
def key841 : Flags.Key := .square 0 0 1000 [494,-768,135,386]
theorem row841_agrees : matchesRow row841 key841 = true := by decide +kernel
def key842 : Flags.Key := .square 2 0 1000 [0,7,611,-7,0,0,225,-611,-225,0,0,-259,-87,259,0,0,-41,87,41,0]
theorem row842_agrees : matchesRow row842 key842 = true := by decide +kernel
def key843 : Flags.Key := .square 2 1 1000 [0,112,-71,-112,0,0,-2,71,2,0,0,589,-359,-589,0,0,77,359,-77,0]
theorem row843_agrees : matchesRow row843 key843 = true := by decide +kernel
def key844 : Flags.Key := .hereditary (.pattern 4 1 30719) 14
theorem row844_agrees : matchesRow row844 key844 = true := by decide +kernel
def key845 : Flags.Key := .hereditary (.pattern 4 3 27351) 10
theorem row845_agrees : matchesRow row845 key845 = true := by decide +kernel
def key846 : Flags.Key := .square 4 1 1000 [0,-265,265,0,0,338,-338,0,0,338,-338,0,0,-448,448,0]
theorem row846_agrees : matchesRow row846 key846 = true := by decide +kernel
def key847 : Flags.Key := .square 4 15 1000 [-64,668,261,63,261,63,256,-559,107,-12,-44,67,-44,67,66,4]
theorem row847_agrees : matchesRow row847 key847 = true := by decide +kernel
def key848 : Flags.Key := .square 4 3 1000 [-196,63,-362,267,-362,267,577,150,50,247,53,-16,53,-16,332,-132]
theorem row848_agrees : matchesRow row848 key848 = true := by decide +kernel
def key849 : Flags.Key := .square 2 0 1000 [0,-20,530,20,0,0,-421,-530,421,0,0,-200,-18,200,0,0,35,18,-35,0]
theorem row849_agrees : matchesRow row849 key849 = true := by decide +kernel
def key850 : Flags.Key := .hereditary (.pattern 4 12 53119) 12
theorem row850_agrees : matchesRow row850 key850 = true := by decide +kernel
def key851 : Flags.Key := .hereditary (.pattern 4 11 43605) 6
theorem row851_agrees : matchesRow row851 key851 = true := by decide +kernel
def key852 : Flags.Key := .square 2 1 1000 [0,-293,74,293,0,0,-116,-74,116,0,0,-299,543,299,0,0,110,-543,-110,0]
theorem row852_agrees : matchesRow row852 key852 = true := by decide +kernel
def key853 : Flags.Key := .hereditary (.pattern 4 7 27029) 6
theorem row853_agrees : matchesRow row853 key853 = true := by decide +kernel
def key854 : Flags.Key := .square 2 1 1000 [21,65,96,65,62,38,-347,96,-347,677,128,30,-54,30,-141,-385,75,-54,75,-256]
theorem row854_agrees : matchesRow row854 key854 = true := by decide +kernel
def key855 : Flags.Key := .square 2 0 1000 [-237,167,154,167,92,-134,49,154,49,-2,690,-67,-120,-67,248,-451,-121,-120,-121,-37]
theorem row855_agrees : matchesRow row855 key855 = true := by decide +kernel
def key856 : Flags.Key := .square 2 1 1000 [365,95,-181,95,-386,-113,-9,-181,-9,-77,273,-344,-86,-344,-1,-409,-22,-86,-22,346]
theorem row856_agrees : matchesRow row856 key856 = true := by decide +kernel
def key857 : Flags.Key := .square 4 63 1000 [-225,338,338,-9,338,-9,-9,-298,338,-9,-9,-298,-9,-298,-298,368]
theorem row857_agrees : matchesRow row857 key857 = true := by decide +kernel
def key858 : Flags.Key := .hereditary (.pattern 4 30 65535) 14
theorem row858_agrees : matchesRow row858 key858 = true := by decide +kernel
def key859 : Flags.Key := .hereditary (.pattern 4 11 36759) 12
theorem row859_agrees : matchesRow row859 key859 = true := by decide +kernel
def key860 : Flags.Key := .square 2 1 1000 [300,103,-83,103,-400,-206,-121,-83,-121,-144,55,-25,-9,-25,193,-554,-81,-9,-81,511]
theorem row860_agrees : matchesRow row860 key860 = true := by decide +kernel
def key861 : Flags.Key := .square 2 1 1000 [-407,-43,59,-43,365,183,175,59,175,-108,72,428,118,428,154,178,-154,118,-154,-287]
theorem row861_agrees : matchesRow row861 key861 = true := by decide +kernel
def key862 : Flags.Key := .hereditary (.pattern 4 15 32447) 12
theorem row862_agrees : matchesRow row862 key862 = true := by decide +kernel
def key863 : Flags.Key := .hereditary (.pattern 4 31 31709) 10
theorem row863_agrees : matchesRow row863 key863 = true := by decide +kernel
def key864 : Flags.Key := .square 2 0 1000 [199,-99,-77,-99,-144,571,4,-77,4,-278,-584,-67,65,-67,115,26,-82,65,-82,345]
theorem row864_agrees : matchesRow row864 key864 = true := by decide +kernel
def key865 : Flags.Key := .hereditary (.pattern 4 13 29371) 10
theorem row865_agrees : matchesRow row865 key865 = true := by decide +kernel
def key866 : Flags.Key := .square 2 0 1000 [-169,123,328,123,160,-121,-376,328,-376,-164,497,-133,-128,-133,142,102,-116,-128,-116,56]
theorem row866_agrees : matchesRow row866 key866 = true := by decide +kernel
def key867 : Flags.Key := .hereditary (.pattern 4 11 32663) 12
theorem row867_agrees : matchesRow row867 key867 = true := by decide +kernel
def key868 : Flags.Key := .hereditary (.pattern 4 13 5119) 10
theorem row868_agrees : matchesRow row868 key868 = true := by decide +kernel
def key869 : Flags.Key := .square 2 1 1000 [429,5,-90,5,-357,34,-346,-90,-346,45,5,-73,-184,-73,59,-467,217,-184,217,186]
theorem row869_agrees : matchesRow row869 key869 = true := by decide +kernel
def key870 : Flags.Key := .square 2 0 1000 [176,-114,-121,-114,-270,59,340,-121,340,257,-521,41,77,41,-185,381,72,77,72,253]
theorem row870_agrees : matchesRow row870 key870 = true := by decide +kernel
def key871 : Flags.Key := .hereditary (.pattern 4 63 28559) 8
theorem row871_agrees : matchesRow row871 key871 = true := by decide +kernel
def key872 : Flags.Key := .square 2 1 1000 [439,-35,-59,-35,-367,222,-74,-59,-74,-246,229,-259,-24,-259,-153,-431,-2,-24,-2,381]
theorem row872_agrees : matchesRow row872 key872 = true := by decide +kernel
def key873 : Flags.Key := .hereditary (.pattern 4 13 34783) 10
theorem row873_agrees : matchesRow row873 key873 = true := by decide +kernel
def key874 : Flags.Key := .hereditary (.pattern 4 13 62387) 10
theorem row874_agrees : matchesRow row874 key874 = true := by decide +kernel
def key875 : Flags.Key := .hereditary (.pattern 4 30 39415) 10
theorem row875_agrees : matchesRow row875 key875 = true := by decide +kernel
def key876 : Flags.Key := .hereditary (.pattern 4 7 32215) 12
theorem row876_agrees : matchesRow row876 key876 = true := by decide +kernel
def key877 : Flags.Key := .hereditary (.pattern 4 3 16175) 10
theorem row877_agrees : matchesRow row877 key877 = true := by decide +kernel
def key878 : Flags.Key := .hereditary (.pattern 4 12 591) 6
theorem row878_agrees : matchesRow row878 key878 = true := by decide +kernel
def key879 : Flags.Key := .hereditary (.pattern 4 31 30967) 10
theorem row879_agrees : matchesRow row879 key879 = true := by decide +kernel
def key880 : Flags.Key := .hereditary (.pattern 4 13 63087) 12
theorem row880_agrees : matchesRow row880 key880 = true := by decide +kernel
def key881 : Flags.Key := .hereditary (.pattern 4 13 13051) 10
theorem row881_agrees : matchesRow row881 key881 = true := by decide +kernel
def key882 : Flags.Key := .hereditary (.pattern 4 30 62807) 10
theorem row882_agrees : matchesRow row882 key882 = true := by decide +kernel
def key883 : Flags.Key := .hereditary (.pattern 4 31 15837) 10
theorem row883_agrees : matchesRow row883 key883 = true := by decide +kernel
def key884 : Flags.Key := .hereditary (.pattern 4 31 4095) 10
theorem row884_agrees : matchesRow row884 key884 = true := by decide +kernel
def key885 : Flags.Key := .hereditary (.pattern 4 13 33407) 8
theorem row885_agrees : matchesRow row885 key885 = true := by decide +kernel
def key886 : Flags.Key := .hereditary (.pattern 4 3 15831) 10
theorem row886_agrees : matchesRow row886 key886 = true := by decide +kernel
def key887 : Flags.Key := .hereditary (.pattern 4 3 60031) 12
theorem row887_agrees : matchesRow row887 key887 = true := by decide +kernel
def key888 : Flags.Key := .hereditary (.pattern 4 13 863) 6
theorem row888_agrees : matchesRow row888 key888 = true := by decide +kernel
def key889 : Flags.Key := .hereditary (.pattern 4 31 29561) 6
theorem row889_agrees : matchesRow row889 key889 = true := by decide +kernel
def key890 : Flags.Key := .hereditary (.pattern 4 12 61439) 14
theorem row890_agrees : matchesRow row890 key890 = true := by decide +kernel
def key891 : Flags.Key := .square 4 1 1000 [0,0,0,0,-624,153,153,254,624,-153,-153,-254,0,0,0,0]
theorem row891_agrees : matchesRow row891 key891 = true := by decide +kernel
def key892 : Flags.Key := .hereditary (.pattern 4 13 7159) 10
theorem row892_agrees : matchesRow row892 key892 = true := by decide +kernel
def key893 : Flags.Key := .hereditary (.pattern 4 3 11991) 10
theorem row893_agrees : matchesRow row893 key893 = true := by decide +kernel
def key894 : Flags.Key := .hereditary (.pattern 4 15 57267) 12
theorem row894_agrees : matchesRow row894 key894 = true := by decide +kernel
def key895 : Flags.Key := .hereditary (.pattern 4 31 8475) 4
theorem row895_agrees : matchesRow row895 key895 = true := by decide +kernel
end Reed.Bitmap
