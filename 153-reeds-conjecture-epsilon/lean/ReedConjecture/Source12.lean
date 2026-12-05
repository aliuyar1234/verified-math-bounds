import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key768 : Flags.Key := .hereditary (.pattern 4 7 3267) 6
theorem row768_agrees : matchesRow row768 key768 = true := by decide +kernel
def key769 : Flags.Key := .hereditary (.pattern 4 15 2421) 4
theorem row769_agrees : matchesRow row769 key769 = true := by decide +kernel
def key770 : Flags.Key := .hereditary (.pattern 4 7 6647) 10
theorem row770_agrees : matchesRow row770 key770 = true := by decide +kernel
def key771 : Flags.Key := .square 2 1 1000 [0,-153,186,153,0,0,-309,-186,309,0,0,-569,144,569,0,0,-49,-144,49,0]
theorem row771_agrees : matchesRow row771 key771 = true := by decide +kernel
def key772 : Flags.Key := .square 2 0 1000 [0,17,583,-17,0,0,-250,-583,250,0,0,-260,-99,260,0,0,-139,99,139,0]
theorem row772_agrees : matchesRow row772 key772 = true := by decide +kernel
def key773 : Flags.Key := .hereditary (.pattern 4 7 38911) 12
theorem row773_agrees : matchesRow row773 key773 = true := by decide +kernel
def key774 : Flags.Key := .square 2 1 1000 [397,-27,35,-27,-360,-122,-295,35,-295,339,46,-186,-37,-186,-122,-320,278,-37,278,241]
theorem row774_agrees : matchesRow row774 key774 = true := by decide +kernel
def key775 : Flags.Key := .square 4 30 1000 [0,327,327,-534,-327,0,0,-19,-327,0,0,-19,534,19,19,0]
theorem row775_agrees : matchesRow row775 key775 = true := by decide +kernel
def key776 : Flags.Key := .hereditary (.pattern 4 12 35567) 10
theorem row776_agrees : matchesRow row776 key776 = true := by decide +kernel
def key777 : Flags.Key := .square 2 1 1000 [0,-273,16,273,0,0,88,-16,-88,0,0,-294,575,294,0,0,19,-575,-19,0]
theorem row777_agrees : matchesRow row777 key777 = true := by decide +kernel
def key778 : Flags.Key := .square 4 15 1000 [8,-718,-176,195,-176,195,-135,496,-66,26,117,-13,117,-13,-209,-69]
theorem row778_agrees : matchesRow row778 key778 = true := by decide +kernel
def key779 : Flags.Key := .square 4 3 1000 [421,-86,-84,-429,-84,-429,-351,-270,-195,-6,144,48,144,48,-363,-146]
theorem row779_agrees : matchesRow row779 key779 = true := by decide +kernel
def key780 : Flags.Key := .square 2 1 1000 [0,-392,-43,392,0,0,-149,43,149,0,0,-105,549,105,0,0,98,-549,-98,0]
theorem row780_agrees : matchesRow row780 key780 = true := by decide +kernel
def key781 : Flags.Key := .square 2 0 1000 [41,-74,-80,-74,-1,102,15,-80,15,-422,-132,98,138,98,74,681,-303,138,-303,242]
theorem row781_agrees : matchesRow row781 key781 = true := by decide +kernel
def key782 : Flags.Key := .square 2 1 1000 [-320,-26,-227,-26,322,307,36,-227,36,40,-17,438,51,438,-117,303,-28,51,-28,-306]
theorem row782_agrees : matchesRow row782 key782 = true := by decide +kernel
def key783 : Flags.Key := .square 2 1 1000 [320,82,-139,82,-386,72,-44,-139,-44,-264,-14,-255,-105,-255,-157,-361,-71,-105,-71,548]
theorem row783_agrees : matchesRow row783 key783 = true := by decide +kernel
def key784 : Flags.Key := .hereditary (.pattern 4 15 16263) 10
theorem row784_agrees : matchesRow row784 key784 = true := by decide +kernel
def key785 : Flags.Key := .hereditary (.pattern 4 31 17279) 6
theorem row785_agrees : matchesRow row785 key785 = true := by decide +kernel
def key786 : Flags.Key := .square 2 1 1000 [0,-88,-208,88,0,0,-320,208,320,0,0,-442,384,442,0,0,-60,-384,60,0]
theorem row786_agrees : matchesRow row786 key786 = true := by decide +kernel
def key787 : Flags.Key := .hereditary (.pattern 4 7 10647) 6
theorem row787_agrees : matchesRow row787 key787 = true := by decide +kernel
def key788 : Flags.Key := .hereditary (.pattern 4 11 33579) 6
theorem row788_agrees : matchesRow row788 key788 = true := by decide +kernel
def key789 : Flags.Key := .square 2 0 1000 [219,-119,-75,-119,-187,411,-124,-75,-124,-54,-664,47,11,47,-89,348,61,11,61,303]
theorem row789_agrees : matchesRow row789 key789 = true := by decide +kernel
def key790 : Flags.Key := .hereditary (.pattern 4 3 19925) 8
theorem row790_agrees : matchesRow row790 key790 = true := by decide +kernel
def key791 : Flags.Key := .hereditary (.pattern 4 13 29825) 6
theorem row791_agrees : matchesRow row791 key791 = true := by decide +kernel
def key792 : Flags.Key := .square 2 1 1000 [360,74,-79,74,-374,62,-225,-79,-225,-41,-4,-170,-74,-170,370,-570,4,-74,4,264]
theorem row792_agrees : matchesRow row792 key792 = true := by decide +kernel
def key793 : Flags.Key := .square 2 0 1000 [163,-91,-42,-91,-121,-246,-103,-42,-103,255,-481,-5,19,-5,-205,225,451,19,451,-245]
theorem row793_agrees : matchesRow row793 key793 = true := by decide +kernel
def key794 : Flags.Key := .square 2 1 1000 [-387,-61,69,-61,335,29,-5,69,-5,71,-66,234,-103,234,286,587,165,-103,165,-316]
theorem row794_agrees : matchesRow row794 key794 = true := by decide +kernel
def key795 : Flags.Key := .square 0 0 1000 [-563,797,8,-217]
theorem row795_agrees : matchesRow row795 key795 = true := by decide +kernel
def key796 : Flags.Key := .hereditary (.pattern 4 11 28175) 6
theorem row796_agrees : matchesRow row796 key796 = true := by decide +kernel
def key797 : Flags.Key := .hereditary (.pattern 4 63 11599) 6
theorem row797_agrees : matchesRow row797 key797 = true := by decide +kernel
def key798 : Flags.Key := .hereditary (.pattern 4 15 16127) 12
theorem row798_agrees : matchesRow row798 key798 = true := by decide +kernel
def key799 : Flags.Key := .hereditary (.pattern 4 3 3903) 10
theorem row799_agrees : matchesRow row799 key799 = true := by decide +kernel
def key800 : Flags.Key := .hereditary (.pattern 4 12 14285) 10
theorem row800_agrees : matchesRow row800 key800 = true := by decide +kernel
def key801 : Flags.Key := .square 2 1 1000 [-9,-50,-17,-50,43,444,-78,-17,-78,475,487,271,-74,271,-297,-245,10,-74,10,-114]
theorem row801_agrees : matchesRow row801 key801 = true := by decide +kernel
def key802 : Flags.Key := .hereditary (.pattern 4 3 65135) 12
theorem row802_agrees : matchesRow row802 key802 = true := by decide +kernel
def key803 : Flags.Key := .hereditary (.pattern 4 15 7103) 10
theorem row803_agrees : matchesRow row803 key803 = true := by decide +kernel
def key804 : Flags.Key := .hereditary (.pattern 4 11 34319) 6
theorem row804_agrees : matchesRow row804 key804 = true := by decide +kernel
def key805 : Flags.Key := .hereditary (.pattern 4 13 6111) 10
theorem row805_agrees : matchesRow row805 key805 = true := by decide +kernel
def key806 : Flags.Key := .hereditary (.pattern 4 3 65495) 12
theorem row806_agrees : matchesRow row806 key806 = true := by decide +kernel
def key807 : Flags.Key := .hereditary (.pattern 4 31 31155) 10
theorem row807_agrees : matchesRow row807 key807 = true := by decide +kernel
def key808 : Flags.Key := .hereditary (.pattern 4 15 32695) 12
theorem row808_agrees : matchesRow row808 key808 = true := by decide +kernel
def key809 : Flags.Key := .hereditary (.pattern 4 30 30579) 10
theorem row809_agrees : matchesRow row809 key809 = true := by decide +kernel
def key810 : Flags.Key := .hereditary (.pattern 4 15 7155) 10
theorem row810_agrees : matchesRow row810 key810 = true := by decide +kernel
def key811 : Flags.Key := .hereditary (.pattern 4 31 61751) 10
theorem row811_agrees : matchesRow row811 key811 = true := by decide +kernel
def key812 : Flags.Key := .hereditary (.pattern 4 7 10143) 10
theorem row812_agrees : matchesRow row812 key812 = true := by decide +kernel
def key813 : Flags.Key := .hereditary (.pattern 4 13 42991) 12
theorem row813_agrees : matchesRow row813 key813 = true := by decide +kernel
def key814 : Flags.Key := .hereditary (.pattern 4 31 14571) 8
theorem row814_agrees : matchesRow row814 key814 = true := by decide +kernel
def key815 : Flags.Key := .hereditary (.pattern 4 15 55671) 10
theorem row815_agrees : matchesRow row815 key815 = true := by decide +kernel
def key816 : Flags.Key := .hereditary (.pattern 4 31 23543) 10
theorem row816_agrees : matchesRow row816 key816 = true := by decide +kernel
def key817 : Flags.Key := .hereditary (.pattern 4 13 30459) 12
theorem row817_agrees : matchesRow row817 key817 = true := by decide +kernel
def key818 : Flags.Key := .hereditary (.pattern 4 31 62323) 10
theorem row818_agrees : matchesRow row818 key818 = true := by decide +kernel
def key819 : Flags.Key := .hereditary (.pattern 4 13 767) 8
theorem row819_agrees : matchesRow row819 key819 = true := by decide +kernel
def key820 : Flags.Key := .hereditary (.pattern 4 7 1023) 10
theorem row820_agrees : matchesRow row820 key820 = true := by decide +kernel
def key821 : Flags.Key := .hereditary (.pattern 4 15 54909) 10
theorem row821_agrees : matchesRow row821 key821 = true := by decide +kernel
def key822 : Flags.Key := .hereditary (.pattern 4 3 27605) 10
theorem row822_agrees : matchesRow row822 key822 = true := by decide +kernel
def key823 : Flags.Key := .hereditary (.pattern 4 13 41855) 10
theorem row823_agrees : matchesRow row823 key823 = true := by decide +kernel
def key824 : Flags.Key := .hereditary (.pattern 4 30 1679) 6
theorem row824_agrees : matchesRow row824 key824 = true := by decide +kernel
def key825 : Flags.Key := .hereditary (.pattern 4 31 7163) 10
theorem row825_agrees : matchesRow row825 key825 = true := by decide +kernel
def key826 : Flags.Key := .hereditary (.pattern 4 31 24851) 4
theorem row826_agrees : matchesRow row826 key826 = true := by decide +kernel
def key827 : Flags.Key := .hereditary (.pattern 4 13 13217) 6
theorem row827_agrees : matchesRow row827 key827 = true := by decide +kernel
def key828 : Flags.Key := .hereditary (.pattern 4 3 26837) 8
theorem row828_agrees : matchesRow row828 key828 = true := by decide +kernel
def key829 : Flags.Key := .hereditary (.pattern 4 15 2429) 6
theorem row829_agrees : matchesRow row829 key829 = true := by decide +kernel
def key830 : Flags.Key := .hereditary (.pattern 4 13 30379) 10
theorem row830_agrees : matchesRow row830 key830 = true := by decide +kernel
def key831 : Flags.Key := .hereditary (.pattern 4 13 30639) 12
theorem row831_agrees : matchesRow row831 key831 = true := by decide +kernel
end Reed.Bitmap
