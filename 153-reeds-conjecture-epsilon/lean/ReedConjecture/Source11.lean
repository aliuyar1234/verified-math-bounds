import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key704 : Flags.Key := .square 4 15 1000 [180,477,293,-34,293,-34,107,-634,76,-293,37,16,37,16,-106,-216]
theorem row704_agrees : matchesRow row704 key704 = true := by decide +kernel
def key705 : Flags.Key := .square 4 12 1000 [0,-482,-494,118,494,-2,0,-68,482,0,2,-70,-118,70,68,0]
theorem row705_agrees : matchesRow row705 key705 = true := by decide +kernel
def key706 : Flags.Key := .square 2 1 1000 [0,-456,15,456,0,0,-46,-15,46,0,0,-91,525,91,0,0,77,-525,-77,0]
theorem row706_agrees : matchesRow row706 key706 = true := by decide +kernel
def key707 : Flags.Key := .split (.pattern 4 63 64160) 50 false true true
theorem row707_agrees : matchesRow row707 key707 = true := by decide +kernel
def key708 : Flags.Key := .square 2 1 1000 [0,-262,118,262,0,0,340,-118,-340,0,0,-219,503,219,0,0,33,-503,-33,0]
theorem row708_agrees : matchesRow row708 key708 = true := by decide +kernel
def key709 : Flags.Key := .square 4 7 1000 [-110,42,283,-82,283,-82,-364,-2,283,-82,-364,-2,-364,-2,558,134]
theorem row709_agrees : matchesRow row709 key709 = true := by decide +kernel
def key710 : Flags.Key := .hereditary (.pattern 4 15 16287) 12
theorem row710_agrees : matchesRow row710 key710 = true := by decide +kernel
def key711 : Flags.Key := .square 2 0 1000 [-61,80,62,80,-91,-71,-315,62,-315,621,196,-110,-81,-110,27,-231,351,-81,351,-44]
theorem row711_agrees : matchesRow row711 key711 = true := by decide +kernel
def key712 : Flags.Key := .square 2 1 1000 [0,157,27,-157,0,0,136,-27,-136,0,0,602,-230,-602,0,0,-202,230,202,0]
theorem row712_agrees : matchesRow row712 key712 = true := by decide +kernel
def key713 : Flags.Key := .square 2 1 1000 [0,332,-253,-332,0,0,-276,253,276,0,0,287,-175,-287,0,0,-369,175,369,0]
theorem row713_agrees : matchesRow row713 key713 = true := by decide +kernel
def key714 : Flags.Key := .square 2 1 1000 [247,82,27,82,-325,-105,-17,27,-17,-321,150,-432,-195,-432,219,-252,88,-195,88,325]
theorem row714_agrees : matchesRow row714 key714 = true := by decide +kernel
def key715 : Flags.Key := .hereditary (.pattern 4 11 35379) 6
theorem row715_agrees : matchesRow row715 key715 = true := by decide +kernel
def key716 : Flags.Key := .hereditary (.pattern 4 11 1357) 6
theorem row716_agrees : matchesRow row716 key716 = true := by decide +kernel
def key717 : Flags.Key := .square 2 0 1000 [-204,114,259,114,140,-211,18,259,18,348,617,-90,-71,-90,86,-408,-59,-71,-59,-156]
theorem row717_agrees : matchesRow row717 key717 = true := by decide +kernel
def key718 : Flags.Key := .split (.pattern 4 31 59528) 35 false true true
theorem row718_agrees : matchesRow row718 key718 = true := by decide +kernel
def key719 : Flags.Key := .square 2 1 1000 [329,4,88,4,-346,149,-265,88,-265,258,206,-167,-147,-167,133,-493,154,-147,154,279]
theorem row719_agrees : matchesRow row719 key719 = true := by decide +kernel
def key720 : Flags.Key := .hereditary (.pattern 4 11 59775) 10
theorem row720_agrees : matchesRow row720 key720 = true := by decide +kernel
def key721 : Flags.Key := .hereditary (.pattern 4 31 46431) 10
theorem row721_agrees : matchesRow row721 key721 = true := by decide +kernel
def key722 : Flags.Key := .hereditary (.pattern 4 3 31957) 10
theorem row722_agrees : matchesRow row722 key722 = true := by decide +kernel
def key723 : Flags.Key := .hereditary (.pattern 4 3 23765) 8
theorem row723_agrees : matchesRow row723 key723 = true := by decide +kernel
def key724 : Flags.Key := .hereditary (.pattern 4 12 28399) 12
theorem row724_agrees : matchesRow row724 key724 = true := by decide +kernel
def key725 : Flags.Key := .square 0 0 1000 [-462,769,-215,-386]
theorem row725_agrees : matchesRow row725 key725 = true := by decide +kernel
def key726 : Flags.Key := .square 2 1 1000 [-345,-76,55,-76,315,51,-67,55,-67,145,-180,324,2,324,311,461,173,2,173,-346]
theorem row726_agrees : matchesRow row726 key726 = true := by decide +kernel
def key727 : Flags.Key := .hereditary (.pattern 4 31 15863) 10
theorem row727_agrees : matchesRow row727 key727 = true := by decide +kernel
def key728 : Flags.Key := .hereditary (.pattern 4 15 56695) 10
theorem row728_agrees : matchesRow row728 key728 = true := by decide +kernel
def key729 : Flags.Key := .square 2 1 1000 [403,55,-88,55,-400,133,-88,-88,-88,-81,-189,-253,-181,-253,0,-523,78,-181,78,318]
theorem row729_agrees : matchesRow row729 key729 = true := by decide +kernel
def key730 : Flags.Key := .hereditary (.pattern 4 31 63255) 10
theorem row730_agrees : matchesRow row730 key730 = true := by decide +kernel
def key731 : Flags.Key := .square 2 1 1000 [293,42,-201,42,-317,207,-241,-201,-241,-50,139,-222,63,-222,461,-420,79,63,79,197]
theorem row731_agrees : matchesRow row731 key731 = true := by decide +kernel
def key732 : Flags.Key := .hereditary (.pattern 4 3 10883) 6
theorem row732_agrees : matchesRow row732 key732 = true := by decide +kernel
def key733 : Flags.Key := .hereditary (.pattern 4 3 10755) 4
theorem row733_agrees : matchesRow row733 key733 = true := by decide +kernel
def key734 : Flags.Key := .hereditary (.pattern 4 63 8071) 6
theorem row734_agrees : matchesRow row734 key734 = true := by decide +kernel
def key735 : Flags.Key := .square 2 0 1000 [-223,159,-126,159,81,-166,-22,-126,-22,-247,656,41,-99,41,432,-338,-73,-99,-73,-80]
theorem row735_agrees : matchesRow row735 key735 = true := by decide +kernel
def key736 : Flags.Key := .hereditary (.pattern 4 31 11743) 10
theorem row736_agrees : matchesRow row736 key736 = true := by decide +kernel
def key737 : Flags.Key := .hereditary (.pattern 4 13 13295) 10
theorem row737_agrees : matchesRow row737 key737 = true := by decide +kernel
def key738 : Flags.Key := .hereditary (.pattern 4 3 32213) 10
theorem row738_agrees : matchesRow row738 key738 = true := by decide +kernel
def key739 : Flags.Key := .hereditary (.pattern 4 15 32663) 12
theorem row739_agrees : matchesRow row739 key739 = true := by decide +kernel
def key740 : Flags.Key := .hereditary (.pattern 4 31 8187) 10
theorem row740_agrees : matchesRow row740 key740 = true := by decide +kernel
def key741 : Flags.Key := .hereditary (.pattern 4 31 24859) 4
theorem row741_agrees : matchesRow row741 key741 = true := by decide +kernel
def key742 : Flags.Key := .square 2 1 1000 [63,11,29,11,16,279,-258,29,-258,334,408,50,-18,50,-526,-356,199,-18,199,-123]
theorem row742_agrees : matchesRow row742 key742 = true := by decide +kernel
def key743 : Flags.Key := .square 2 0 1000 [-196,108,-64,108,130,45,268,-64,268,-69,579,34,-4,34,94,-330,-374,-4,-374,165]
theorem row743_agrees : matchesRow row743 key743 = true := by decide +kernel
def key744 : Flags.Key := .hereditary (.pattern 4 31 127) 4
theorem row744_agrees : matchesRow row744 key744 = true := by decide +kernel
def key745 : Flags.Key := .hereditary (.pattern 4 31 1935) 6
theorem row745_agrees : matchesRow row745 key745 = true := by decide +kernel
def key746 : Flags.Key := .hereditary (.pattern 4 31 14847) 10
theorem row746_agrees : matchesRow row746 key746 = true := by decide +kernel
def key747 : Flags.Key := .hereditary (.pattern 4 13 23893) 8
theorem row747_agrees : matchesRow row747 key747 = true := by decide +kernel
def key748 : Flags.Key := .hereditary (.pattern 4 1 28671) 14
theorem row748_agrees : matchesRow row748 key748 = true := by decide +kernel
def key749 : Flags.Key := .hereditary (.pattern 4 31 14169) 6
theorem row749_agrees : matchesRow row749 key749 = true := by decide +kernel
def key750 : Flags.Key := .hereditary (.pattern 4 3 5527) 8
theorem row750_agrees : matchesRow row750 key750 = true := by decide +kernel
def key751 : Flags.Key := .hereditary (.pattern 4 63 15559) 6
theorem row751_agrees : matchesRow row751 key751 = true := by decide +kernel
def key752 : Flags.Key := .hereditary (.pattern 4 3 61051) 12
theorem row752_agrees : matchesRow row752 key752 = true := by decide +kernel
def key753 : Flags.Key := .hereditary (.pattern 4 11 43903) 10
theorem row753_agrees : matchesRow row753 key753 = true := by decide +kernel
def key754 : Flags.Key := .hereditary (.pattern 4 15 16015) 10
theorem row754_agrees : matchesRow row754 key754 = true := by decide +kernel
def key755 : Flags.Key := .hereditary (.pattern 4 31 32221) 10
theorem row755_agrees : matchesRow row755 key755 = true := by decide +kernel
def key756 : Flags.Key := .hereditary (.pattern 4 3 28543) 12
theorem row756_agrees : matchesRow row756 key756 = true := by decide +kernel
def key757 : Flags.Key := .hereditary (.pattern 4 31 4087) 10
theorem row757_agrees : matchesRow row757 key757 = true := by decide +kernel
def key758 : Flags.Key := .hereditary (.pattern 4 31 1919) 6
theorem row758_agrees : matchesRow row758 key758 = true := by decide +kernel
def key759 : Flags.Key := .hereditary (.pattern 4 11 37815) 12
theorem row759_agrees : matchesRow row759 key759 = true := by decide +kernel
def key760 : Flags.Key := .hereditary (.pattern 4 7 55295) 14
theorem row760_agrees : matchesRow row760 key760 = true := by decide +kernel
def key761 : Flags.Key := .hereditary (.pattern 4 31 379) 4
theorem row761_agrees : matchesRow row761 key761 = true := by decide +kernel
def key762 : Flags.Key := .hereditary (.pattern 4 3 56703) 12
theorem row762_agrees : matchesRow row762 key762 = true := by decide +kernel
def key763 : Flags.Key := .hereditary (.pattern 4 11 38807) 12
theorem row763_agrees : matchesRow row763 key763 = true := by decide +kernel
def key764 : Flags.Key := .hereditary (.pattern 4 31 61759) 10
theorem row764_agrees : matchesRow row764 key764 = true := by decide +kernel
def key765 : Flags.Key := .hereditary (.pattern 4 3 61295) 12
theorem row765_agrees : matchesRow row765 key765 = true := by decide +kernel
def key766 : Flags.Key := .hereditary (.pattern 4 31 12923) 6
theorem row766_agrees : matchesRow row766 key766 = true := by decide +kernel
def key767 : Flags.Key := .hereditary (.pattern 4 31 10487) 8
theorem row767_agrees : matchesRow row767 key767 = true := by decide +kernel
end Reed.Bitmap
