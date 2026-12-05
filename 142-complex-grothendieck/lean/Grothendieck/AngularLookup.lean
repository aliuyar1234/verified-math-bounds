import Grothendieck.Lookup
import Lean.Elab.Term

namespace Grothendieck.Harmonic

/-- Cache the 97 Fourier numerators of one direction as a single integer. The
following blocks verify every numeral against the input Laurent polynomial. -/
elab "angular_numeral " k:num : term => pure (Lean.mkIntLit (packedRow k.getNat))

private def keys0 : Array ℤ := #[angular_numeral 0, angular_numeral 1, angular_numeral 2, angular_numeral 3, angular_numeral 4, angular_numeral 5, angular_numeral 6, angular_numeral 7, angular_numeral 8, angular_numeral 9, angular_numeral 10, angular_numeral 11, angular_numeral 12, angular_numeral 13, angular_numeral 14, angular_numeral 15, angular_numeral 16, angular_numeral 17, angular_numeral 18, angular_numeral 19, angular_numeral 20, angular_numeral 21, angular_numeral 22, angular_numeral 23, angular_numeral 24, angular_numeral 25, angular_numeral 26, angular_numeral 27, angular_numeral 28, angular_numeral 29, angular_numeral 30, angular_numeral 31]
private def keys1 : Array ℤ := #[angular_numeral 32, angular_numeral 33, angular_numeral 34, angular_numeral 35, angular_numeral 36, angular_numeral 37, angular_numeral 38, angular_numeral 39, angular_numeral 40, angular_numeral 41, angular_numeral 42, angular_numeral 43, angular_numeral 44, angular_numeral 45, angular_numeral 46, angular_numeral 47, angular_numeral 48, angular_numeral 49, angular_numeral 50, angular_numeral 51, angular_numeral 52, angular_numeral 53, angular_numeral 54, angular_numeral 55, angular_numeral 56, angular_numeral 57, angular_numeral 58, angular_numeral 59, angular_numeral 60, angular_numeral 61, angular_numeral 62, angular_numeral 63]
private def keys2 : Array ℤ := #[angular_numeral 64, angular_numeral 65, angular_numeral 66, angular_numeral 67, angular_numeral 68, angular_numeral 69, angular_numeral 70, angular_numeral 71, angular_numeral 72, angular_numeral 73, angular_numeral 74, angular_numeral 75, angular_numeral 76, angular_numeral 77, angular_numeral 78, angular_numeral 79, angular_numeral 80, angular_numeral 81, angular_numeral 82, angular_numeral 83, angular_numeral 84, angular_numeral 85, angular_numeral 86, angular_numeral 87, angular_numeral 88, angular_numeral 89, angular_numeral 90, angular_numeral 91, angular_numeral 92, angular_numeral 93, angular_numeral 94, angular_numeral 95]
private def keys3 : Array ℤ := #[angular_numeral 96, angular_numeral 97, angular_numeral 98, angular_numeral 99, angular_numeral 100, angular_numeral 101, angular_numeral 102, angular_numeral 103, angular_numeral 104, angular_numeral 105, angular_numeral 106, angular_numeral 107, angular_numeral 108, angular_numeral 109, angular_numeral 110, angular_numeral 111, angular_numeral 112, angular_numeral 113, angular_numeral 114, angular_numeral 115, angular_numeral 116, angular_numeral 117, angular_numeral 118, angular_numeral 119, angular_numeral 120, angular_numeral 121, angular_numeral 122, angular_numeral 123, angular_numeral 124, angular_numeral 125, angular_numeral 126, angular_numeral 127]
private def keys4 : Array ℤ := #[angular_numeral 128, angular_numeral 129, angular_numeral 130, angular_numeral 131, angular_numeral 132, angular_numeral 133, angular_numeral 134, angular_numeral 135, angular_numeral 136, angular_numeral 137, angular_numeral 138, angular_numeral 139, angular_numeral 140, angular_numeral 141, angular_numeral 142, angular_numeral 143, angular_numeral 144, angular_numeral 145, angular_numeral 146, angular_numeral 147, angular_numeral 148, angular_numeral 149, angular_numeral 150, angular_numeral 151, angular_numeral 152, angular_numeral 153, angular_numeral 154, angular_numeral 155, angular_numeral 156, angular_numeral 157, angular_numeral 158, angular_numeral 159]
private def keys5 : Array ℤ := #[angular_numeral 160, angular_numeral 161, angular_numeral 162, angular_numeral 163, angular_numeral 164, angular_numeral 165, angular_numeral 166, angular_numeral 167, angular_numeral 168, angular_numeral 169, angular_numeral 170, angular_numeral 171, angular_numeral 172, angular_numeral 173, angular_numeral 174, angular_numeral 175, angular_numeral 176, angular_numeral 177, angular_numeral 178, angular_numeral 179, angular_numeral 180, angular_numeral 181, angular_numeral 182, angular_numeral 183, angular_numeral 184, angular_numeral 185, angular_numeral 186, angular_numeral 187, angular_numeral 188, angular_numeral 189, angular_numeral 190, angular_numeral 191]
private def keys6 : Array ℤ := #[angular_numeral 192, angular_numeral 193, angular_numeral 194, angular_numeral 195, angular_numeral 196, angular_numeral 197, angular_numeral 198, angular_numeral 199, angular_numeral 200, angular_numeral 201, angular_numeral 202, angular_numeral 203, angular_numeral 204, angular_numeral 205, angular_numeral 206, angular_numeral 207, angular_numeral 208, angular_numeral 209, angular_numeral 210, angular_numeral 211, angular_numeral 212, angular_numeral 213, angular_numeral 214, angular_numeral 215, angular_numeral 216, angular_numeral 217, angular_numeral 218, angular_numeral 219, angular_numeral 220, angular_numeral 221, angular_numeral 222, angular_numeral 223]
private def keys7 : Array ℤ := #[angular_numeral 224, angular_numeral 225, angular_numeral 226, angular_numeral 227, angular_numeral 228, angular_numeral 229, angular_numeral 230, angular_numeral 231, angular_numeral 232, angular_numeral 233, angular_numeral 234, angular_numeral 235, angular_numeral 236, angular_numeral 237, angular_numeral 238, angular_numeral 239, angular_numeral 240, angular_numeral 241, angular_numeral 242, angular_numeral 243, angular_numeral 244, angular_numeral 245, angular_numeral 246, angular_numeral 247, angular_numeral 248, angular_numeral 249, angular_numeral 250, angular_numeral 251, angular_numeral 252, angular_numeral 253, angular_numeral 254, angular_numeral 255]
private def keys8 : Array ℤ := #[angular_numeral 256, angular_numeral 257, angular_numeral 258, angular_numeral 259, angular_numeral 260, angular_numeral 261, angular_numeral 262, angular_numeral 263, angular_numeral 264, angular_numeral 265, angular_numeral 266, angular_numeral 267, angular_numeral 268, angular_numeral 269, angular_numeral 270, angular_numeral 271, angular_numeral 272, angular_numeral 273, angular_numeral 274, angular_numeral 275, angular_numeral 276, angular_numeral 277, angular_numeral 278, angular_numeral 279, angular_numeral 280, angular_numeral 281, angular_numeral 282, angular_numeral 283, angular_numeral 284, angular_numeral 285, angular_numeral 286, angular_numeral 287]
private def keys9 : Array ℤ := #[angular_numeral 288, angular_numeral 289, angular_numeral 290, angular_numeral 291, angular_numeral 292, angular_numeral 293, angular_numeral 294, angular_numeral 295, angular_numeral 296, angular_numeral 297, angular_numeral 298, angular_numeral 299, angular_numeral 300, angular_numeral 301, angular_numeral 302, angular_numeral 303, angular_numeral 304, angular_numeral 305, angular_numeral 306, angular_numeral 307, angular_numeral 308, angular_numeral 309, angular_numeral 310, angular_numeral 311, angular_numeral 312, angular_numeral 313, angular_numeral 314, angular_numeral 315, angular_numeral 316, angular_numeral 317, angular_numeral 318, angular_numeral 319]
private def keys10 : Array ℤ := #[angular_numeral 320, angular_numeral 321, angular_numeral 322, angular_numeral 323, angular_numeral 324, angular_numeral 325, angular_numeral 326, angular_numeral 327, angular_numeral 328, angular_numeral 329, angular_numeral 330, angular_numeral 331, angular_numeral 332, angular_numeral 333, angular_numeral 334, angular_numeral 335, angular_numeral 336, angular_numeral 337, angular_numeral 338, angular_numeral 339, angular_numeral 340, angular_numeral 341, angular_numeral 342, angular_numeral 343, angular_numeral 344, angular_numeral 345, angular_numeral 346, angular_numeral 347, angular_numeral 348, angular_numeral 349, angular_numeral 350, angular_numeral 351]
private def keys11 : Array ℤ := #[angular_numeral 352, angular_numeral 353, angular_numeral 354, angular_numeral 355, angular_numeral 356, angular_numeral 357, angular_numeral 358, angular_numeral 359, angular_numeral 360, angular_numeral 361, angular_numeral 362, angular_numeral 363, angular_numeral 364, angular_numeral 365, angular_numeral 366, angular_numeral 367, angular_numeral 368, angular_numeral 369, angular_numeral 370, angular_numeral 371, angular_numeral 372, angular_numeral 373, angular_numeral 374, angular_numeral 375, angular_numeral 376, angular_numeral 377, angular_numeral 378, angular_numeral 379, angular_numeral 380, angular_numeral 381, angular_numeral 382, angular_numeral 383]
private def keys12 : Array ℤ := #[angular_numeral 384, angular_numeral 385, angular_numeral 386, angular_numeral 387, angular_numeral 388, angular_numeral 389, angular_numeral 390, angular_numeral 391, angular_numeral 392, angular_numeral 393, angular_numeral 394, angular_numeral 395, angular_numeral 396, angular_numeral 397, angular_numeral 398, angular_numeral 399, angular_numeral 400, angular_numeral 401, angular_numeral 402, angular_numeral 403, angular_numeral 404, angular_numeral 405, angular_numeral 406, angular_numeral 407, angular_numeral 408, angular_numeral 409, angular_numeral 410, angular_numeral 411, angular_numeral 412, angular_numeral 413, angular_numeral 414, angular_numeral 415]
private def keys13 : Array ℤ := #[angular_numeral 416, angular_numeral 417, angular_numeral 418, angular_numeral 419, angular_numeral 420, angular_numeral 421, angular_numeral 422, angular_numeral 423, angular_numeral 424, angular_numeral 425, angular_numeral 426, angular_numeral 427, angular_numeral 428, angular_numeral 429, angular_numeral 430, angular_numeral 431, angular_numeral 432, angular_numeral 433, angular_numeral 434, angular_numeral 435, angular_numeral 436, angular_numeral 437, angular_numeral 438, angular_numeral 439, angular_numeral 440, angular_numeral 441, angular_numeral 442, angular_numeral 443, angular_numeral 444, angular_numeral 445, angular_numeral 446, angular_numeral 447]
private def keys14 : Array ℤ := #[angular_numeral 448, angular_numeral 449, angular_numeral 450, angular_numeral 451, angular_numeral 452, angular_numeral 453, angular_numeral 454, angular_numeral 455, angular_numeral 456, angular_numeral 457, angular_numeral 458, angular_numeral 459, angular_numeral 460, angular_numeral 461, angular_numeral 462, angular_numeral 463, angular_numeral 464, angular_numeral 465, angular_numeral 466, angular_numeral 467, angular_numeral 468, angular_numeral 469, angular_numeral 470, angular_numeral 471, angular_numeral 472, angular_numeral 473, angular_numeral 474, angular_numeral 475, angular_numeral 476, angular_numeral 477, angular_numeral 478, angular_numeral 479]
private def keys15 : Array ℤ := #[angular_numeral 480, angular_numeral 481, angular_numeral 482, angular_numeral 483, angular_numeral 484, angular_numeral 485, angular_numeral 486, angular_numeral 487, angular_numeral 488, angular_numeral 489, angular_numeral 490, angular_numeral 491, angular_numeral 492, angular_numeral 493, angular_numeral 494, angular_numeral 495, angular_numeral 496, angular_numeral 497, angular_numeral 498, angular_numeral 499, angular_numeral 500, angular_numeral 501, angular_numeral 502, angular_numeral 503, angular_numeral 504, angular_numeral 505, angular_numeral 506, angular_numeral 507, angular_numeral 508, angular_numeral 509, angular_numeral 510, angular_numeral 511]
private def keys16 : Array ℤ := #[angular_numeral 512, angular_numeral 513, angular_numeral 514, angular_numeral 515, angular_numeral 516, angular_numeral 517, angular_numeral 518, angular_numeral 519, angular_numeral 520, angular_numeral 521, angular_numeral 522, angular_numeral 523, angular_numeral 524, angular_numeral 525, angular_numeral 526, angular_numeral 527, angular_numeral 528, angular_numeral 529, angular_numeral 530, angular_numeral 531, angular_numeral 532, angular_numeral 533, angular_numeral 534, angular_numeral 535, angular_numeral 536, angular_numeral 537, angular_numeral 538, angular_numeral 539, angular_numeral 540, angular_numeral 541, angular_numeral 542, angular_numeral 543]
private def keys17 : Array ℤ := #[angular_numeral 544, angular_numeral 545, angular_numeral 546, angular_numeral 547, angular_numeral 548, angular_numeral 549, angular_numeral 550, angular_numeral 551, angular_numeral 552, angular_numeral 553, angular_numeral 554, angular_numeral 555, angular_numeral 556, angular_numeral 557, angular_numeral 558, angular_numeral 559, angular_numeral 560, angular_numeral 561, angular_numeral 562, angular_numeral 563, angular_numeral 564, angular_numeral 565, angular_numeral 566, angular_numeral 567, angular_numeral 568, angular_numeral 569, angular_numeral 570, angular_numeral 571, angular_numeral 572, angular_numeral 573, angular_numeral 574, angular_numeral 575]
private def keys18 : Array ℤ := #[angular_numeral 576, angular_numeral 577, angular_numeral 578, angular_numeral 579, angular_numeral 580, angular_numeral 581, angular_numeral 582, angular_numeral 583, angular_numeral 584, angular_numeral 585, angular_numeral 586, angular_numeral 587, angular_numeral 588, angular_numeral 589, angular_numeral 590, angular_numeral 591, angular_numeral 592, angular_numeral 593, angular_numeral 594, angular_numeral 595, angular_numeral 596, angular_numeral 597, angular_numeral 598, angular_numeral 599, angular_numeral 600, angular_numeral 601, angular_numeral 602, angular_numeral 603, angular_numeral 604, angular_numeral 605, angular_numeral 606, angular_numeral 607]
private def keys19 : Array ℤ := #[angular_numeral 608, angular_numeral 609, angular_numeral 610, angular_numeral 611, angular_numeral 612, angular_numeral 613, angular_numeral 614, angular_numeral 615, angular_numeral 616, angular_numeral 617, angular_numeral 618, angular_numeral 619, angular_numeral 620, angular_numeral 621, angular_numeral 622, angular_numeral 623, angular_numeral 624, angular_numeral 625, angular_numeral 626, angular_numeral 627, angular_numeral 628, angular_numeral 629, angular_numeral 630, angular_numeral 631, angular_numeral 632, angular_numeral 633, angular_numeral 634, angular_numeral 635, angular_numeral 636, angular_numeral 637, angular_numeral 638, angular_numeral 639]
private def keys20 : Array ℤ := #[angular_numeral 640, angular_numeral 641, angular_numeral 642, angular_numeral 643, angular_numeral 644, angular_numeral 645, angular_numeral 646, angular_numeral 647, angular_numeral 648, angular_numeral 649, angular_numeral 650, angular_numeral 651, angular_numeral 652, angular_numeral 653, angular_numeral 654, angular_numeral 655, angular_numeral 656, angular_numeral 657, angular_numeral 658, angular_numeral 659, angular_numeral 660, angular_numeral 661, angular_numeral 662, angular_numeral 663, angular_numeral 664, angular_numeral 665, angular_numeral 666, angular_numeral 667, angular_numeral 668, angular_numeral 669, angular_numeral 670, angular_numeral 671]
private def keys21 : Array ℤ := #[angular_numeral 672, angular_numeral 673, angular_numeral 674, angular_numeral 675, angular_numeral 676, angular_numeral 677, angular_numeral 678, angular_numeral 679, angular_numeral 680, angular_numeral 681, angular_numeral 682, angular_numeral 683, angular_numeral 684, angular_numeral 685, angular_numeral 686, angular_numeral 687, angular_numeral 688, angular_numeral 689, angular_numeral 690, angular_numeral 691, angular_numeral 692, angular_numeral 693, angular_numeral 694, angular_numeral 695, angular_numeral 696, angular_numeral 697, angular_numeral 698, angular_numeral 699, angular_numeral 700, angular_numeral 701, angular_numeral 702, angular_numeral 703]
private def keys22 : Array ℤ := #[angular_numeral 704, angular_numeral 705, angular_numeral 706, angular_numeral 707, angular_numeral 708, angular_numeral 709, angular_numeral 710, angular_numeral 711, angular_numeral 712, angular_numeral 713, angular_numeral 714, angular_numeral 715, angular_numeral 716, angular_numeral 717, angular_numeral 718, angular_numeral 719, angular_numeral 720, angular_numeral 721, angular_numeral 722, angular_numeral 723, angular_numeral 724, angular_numeral 725, angular_numeral 726, angular_numeral 727, angular_numeral 728, angular_numeral 729, angular_numeral 730, angular_numeral 731, angular_numeral 732, angular_numeral 733, angular_numeral 734, angular_numeral 735]
private def keys23 : Array ℤ := #[angular_numeral 736, angular_numeral 737, angular_numeral 738, angular_numeral 739, angular_numeral 740, angular_numeral 741, angular_numeral 742, angular_numeral 743, angular_numeral 744, angular_numeral 745, angular_numeral 746, angular_numeral 747, angular_numeral 748, angular_numeral 749, angular_numeral 750, angular_numeral 751, angular_numeral 752, angular_numeral 753, angular_numeral 754, angular_numeral 755, angular_numeral 756, angular_numeral 757, angular_numeral 758, angular_numeral 759, angular_numeral 760, angular_numeral 761, angular_numeral 762, angular_numeral 763, angular_numeral 764, angular_numeral 765, angular_numeral 766, angular_numeral 767]
private def keys24 : Array ℤ := #[angular_numeral 768, angular_numeral 769, angular_numeral 770, angular_numeral 771, angular_numeral 772, angular_numeral 773, angular_numeral 774, angular_numeral 775, angular_numeral 776, angular_numeral 777, angular_numeral 778, angular_numeral 779, angular_numeral 780, angular_numeral 781, angular_numeral 782, angular_numeral 783, angular_numeral 784, angular_numeral 785, angular_numeral 786, angular_numeral 787, angular_numeral 788, angular_numeral 789, angular_numeral 790, angular_numeral 791, angular_numeral 792, angular_numeral 793, angular_numeral 794, angular_numeral 795, angular_numeral 796, angular_numeral 797, angular_numeral 798, angular_numeral 799]
private def keys25 : Array ℤ := #[angular_numeral 800, angular_numeral 801, angular_numeral 802, angular_numeral 803, angular_numeral 804, angular_numeral 805, angular_numeral 806, angular_numeral 807, angular_numeral 808, angular_numeral 809, angular_numeral 810, angular_numeral 811, angular_numeral 812, angular_numeral 813, angular_numeral 814, angular_numeral 815, angular_numeral 816, angular_numeral 817, angular_numeral 818, angular_numeral 819, angular_numeral 820, angular_numeral 821, angular_numeral 822, angular_numeral 823, angular_numeral 824, angular_numeral 825, angular_numeral 826, angular_numeral 827, angular_numeral 828, angular_numeral 829, angular_numeral 830, angular_numeral 831]
private def keys26 : Array ℤ := #[angular_numeral 832, angular_numeral 833, angular_numeral 834, angular_numeral 835, angular_numeral 836, angular_numeral 837, angular_numeral 838, angular_numeral 839, angular_numeral 840, angular_numeral 841, angular_numeral 842, angular_numeral 843, angular_numeral 844, angular_numeral 845, angular_numeral 846, angular_numeral 847, angular_numeral 848, angular_numeral 849, angular_numeral 850, angular_numeral 851, angular_numeral 852, angular_numeral 853, angular_numeral 854, angular_numeral 855, angular_numeral 856, angular_numeral 857, angular_numeral 858, angular_numeral 859, angular_numeral 860, angular_numeral 861, angular_numeral 862, angular_numeral 863]
private def keys27 : Array ℤ := #[angular_numeral 864, angular_numeral 865, angular_numeral 866, angular_numeral 867, angular_numeral 868, angular_numeral 869, angular_numeral 870, angular_numeral 871, angular_numeral 872, angular_numeral 873, angular_numeral 874, angular_numeral 875, angular_numeral 876, angular_numeral 877, angular_numeral 878, angular_numeral 879, angular_numeral 880, angular_numeral 881, angular_numeral 882, angular_numeral 883, angular_numeral 884, angular_numeral 885, angular_numeral 886, angular_numeral 887, angular_numeral 888, angular_numeral 889, angular_numeral 890, angular_numeral 891, angular_numeral 892, angular_numeral 893, angular_numeral 894, angular_numeral 895]
private def keys28 : Array ℤ := #[angular_numeral 896, angular_numeral 897, angular_numeral 898, angular_numeral 899, angular_numeral 900, angular_numeral 901, angular_numeral 902, angular_numeral 903, angular_numeral 904, angular_numeral 905, angular_numeral 906, angular_numeral 907, angular_numeral 908, angular_numeral 909, angular_numeral 910, angular_numeral 911, angular_numeral 912, angular_numeral 913, angular_numeral 914, angular_numeral 915, angular_numeral 916, angular_numeral 917, angular_numeral 918, angular_numeral 919, angular_numeral 920, angular_numeral 921, angular_numeral 922, angular_numeral 923, angular_numeral 924, angular_numeral 925, angular_numeral 926, angular_numeral 927]
private def keys29 : Array ℤ := #[angular_numeral 928, angular_numeral 929, angular_numeral 930, angular_numeral 931, angular_numeral 932, angular_numeral 933, angular_numeral 934, angular_numeral 935, angular_numeral 936, angular_numeral 937, angular_numeral 938, angular_numeral 939, angular_numeral 940, angular_numeral 941, angular_numeral 942, angular_numeral 943, angular_numeral 944, angular_numeral 945, angular_numeral 946, angular_numeral 947, angular_numeral 948, angular_numeral 949, angular_numeral 950, angular_numeral 951, angular_numeral 952, angular_numeral 953, angular_numeral 954, angular_numeral 955, angular_numeral 956, angular_numeral 957, angular_numeral 958, angular_numeral 959]
private def keys30 : Array ℤ := #[angular_numeral 960, angular_numeral 961, angular_numeral 962, angular_numeral 963, angular_numeral 964, angular_numeral 965, angular_numeral 966, angular_numeral 967, angular_numeral 968, angular_numeral 969, angular_numeral 970, angular_numeral 971, angular_numeral 972, angular_numeral 973, angular_numeral 974, angular_numeral 975, angular_numeral 976, angular_numeral 977, angular_numeral 978, angular_numeral 979, angular_numeral 980, angular_numeral 981, angular_numeral 982, angular_numeral 983, angular_numeral 984, angular_numeral 985, angular_numeral 986, angular_numeral 987, angular_numeral 988, angular_numeral 989, angular_numeral 990, angular_numeral 991]
private def keys31 : Array ℤ := #[angular_numeral 992, angular_numeral 993, angular_numeral 994, angular_numeral 995, angular_numeral 996, angular_numeral 997, angular_numeral 998, angular_numeral 999, angular_numeral 1000, angular_numeral 1001, angular_numeral 1002, angular_numeral 1003, angular_numeral 1004, angular_numeral 1005, angular_numeral 1006, angular_numeral 1007, angular_numeral 1008, angular_numeral 1009, angular_numeral 1010, angular_numeral 1011, angular_numeral 1012, angular_numeral 1013, angular_numeral 1014, angular_numeral 1015, angular_numeral 1016, angular_numeral 1017, angular_numeral 1018, angular_numeral 1019, angular_numeral 1020, angular_numeral 1021, angular_numeral 1022, angular_numeral 1023]
private def keys32 : Array ℤ := #[angular_numeral 1024]
private def groups : Array (Array ℤ) := #[keys0, keys1, keys2, keys3, keys4, keys5, keys6, keys7, keys8, keys9, keys10, keys11, keys12, keys13, keys14, keys15, keys16, keys17, keys18, keys19, keys20, keys21, keys22, keys23, keys24, keys25, keys26, keys27, keys28, keys29, keys30, keys31, keys32]

def fixedDirection (k : ℕ) : ℤ := ((groups[k/32]?).getD #[])[k%32]?.getD 0

set_option maxHeartbeats 0 in
private theorem checked0 : ∀ j : Fin 32, fixedDirection (0+j.val)=packedRow (0+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked1 : ∀ j : Fin 32, fixedDirection (32+j.val)=packedRow (32+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked2 : ∀ j : Fin 32, fixedDirection (64+j.val)=packedRow (64+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked3 : ∀ j : Fin 32, fixedDirection (96+j.val)=packedRow (96+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked4 : ∀ j : Fin 32, fixedDirection (128+j.val)=packedRow (128+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked5 : ∀ j : Fin 32, fixedDirection (160+j.val)=packedRow (160+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked6 : ∀ j : Fin 32, fixedDirection (192+j.val)=packedRow (192+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked7 : ∀ j : Fin 32, fixedDirection (224+j.val)=packedRow (224+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked8 : ∀ j : Fin 32, fixedDirection (256+j.val)=packedRow (256+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked9 : ∀ j : Fin 32, fixedDirection (288+j.val)=packedRow (288+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked10 : ∀ j : Fin 32, fixedDirection (320+j.val)=packedRow (320+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked11 : ∀ j : Fin 32, fixedDirection (352+j.val)=packedRow (352+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked12 : ∀ j : Fin 32, fixedDirection (384+j.val)=packedRow (384+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked13 : ∀ j : Fin 32, fixedDirection (416+j.val)=packedRow (416+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked14 : ∀ j : Fin 32, fixedDirection (448+j.val)=packedRow (448+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked15 : ∀ j : Fin 32, fixedDirection (480+j.val)=packedRow (480+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked16 : ∀ j : Fin 32, fixedDirection (512+j.val)=packedRow (512+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked17 : ∀ j : Fin 32, fixedDirection (544+j.val)=packedRow (544+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked18 : ∀ j : Fin 32, fixedDirection (576+j.val)=packedRow (576+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked19 : ∀ j : Fin 32, fixedDirection (608+j.val)=packedRow (608+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked20 : ∀ j : Fin 32, fixedDirection (640+j.val)=packedRow (640+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked21 : ∀ j : Fin 32, fixedDirection (672+j.val)=packedRow (672+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked22 : ∀ j : Fin 32, fixedDirection (704+j.val)=packedRow (704+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked23 : ∀ j : Fin 32, fixedDirection (736+j.val)=packedRow (736+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked24 : ∀ j : Fin 32, fixedDirection (768+j.val)=packedRow (768+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked25 : ∀ j : Fin 32, fixedDirection (800+j.val)=packedRow (800+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked26 : ∀ j : Fin 32, fixedDirection (832+j.val)=packedRow (832+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked27 : ∀ j : Fin 32, fixedDirection (864+j.val)=packedRow (864+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked28 : ∀ j : Fin 32, fixedDirection (896+j.val)=packedRow (896+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked29 : ∀ j : Fin 32, fixedDirection (928+j.val)=packedRow (928+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked30 : ∀ j : Fin 32, fixedDirection (960+j.val)=packedRow (960+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked31 : ∀ j : Fin 32, fixedDirection (992+j.val)=packedRow (992+j.val) := by decide +kernel
set_option maxHeartbeats 0 in
private theorem checked32 : ∀ j : Fin 1, fixedDirection (1024+j.val)=packedRow (1024+j.val) := by decide +kernel
theorem fixedDirection_eq (k : ℕ) (hk : k<1025) : fixedDirection k=packedRow k := by
  let j : Fin 32 := ⟨k%32,Nat.mod_lt _ (by decide)⟩
  by_cases h0 : k/32=0
  · have he : k=0+j.val := by dsimp [j]; omega
    exact he ▸ checked0 j
  by_cases h1 : k/32=1
  · have he : k=32+j.val := by dsimp [j]; omega
    exact he ▸ checked1 j
  by_cases h2 : k/32=2
  · have he : k=64+j.val := by dsimp [j]; omega
    exact he ▸ checked2 j
  by_cases h3 : k/32=3
  · have he : k=96+j.val := by dsimp [j]; omega
    exact he ▸ checked3 j
  by_cases h4 : k/32=4
  · have he : k=128+j.val := by dsimp [j]; omega
    exact he ▸ checked4 j
  by_cases h5 : k/32=5
  · have he : k=160+j.val := by dsimp [j]; omega
    exact he ▸ checked5 j
  by_cases h6 : k/32=6
  · have he : k=192+j.val := by dsimp [j]; omega
    exact he ▸ checked6 j
  by_cases h7 : k/32=7
  · have he : k=224+j.val := by dsimp [j]; omega
    exact he ▸ checked7 j
  by_cases h8 : k/32=8
  · have he : k=256+j.val := by dsimp [j]; omega
    exact he ▸ checked8 j
  by_cases h9 : k/32=9
  · have he : k=288+j.val := by dsimp [j]; omega
    exact he ▸ checked9 j
  by_cases h10 : k/32=10
  · have he : k=320+j.val := by dsimp [j]; omega
    exact he ▸ checked10 j
  by_cases h11 : k/32=11
  · have he : k=352+j.val := by dsimp [j]; omega
    exact he ▸ checked11 j
  by_cases h12 : k/32=12
  · have he : k=384+j.val := by dsimp [j]; omega
    exact he ▸ checked12 j
  by_cases h13 : k/32=13
  · have he : k=416+j.val := by dsimp [j]; omega
    exact he ▸ checked13 j
  by_cases h14 : k/32=14
  · have he : k=448+j.val := by dsimp [j]; omega
    exact he ▸ checked14 j
  by_cases h15 : k/32=15
  · have he : k=480+j.val := by dsimp [j]; omega
    exact he ▸ checked15 j
  by_cases h16 : k/32=16
  · have he : k=512+j.val := by dsimp [j]; omega
    exact he ▸ checked16 j
  by_cases h17 : k/32=17
  · have he : k=544+j.val := by dsimp [j]; omega
    exact he ▸ checked17 j
  by_cases h18 : k/32=18
  · have he : k=576+j.val := by dsimp [j]; omega
    exact he ▸ checked18 j
  by_cases h19 : k/32=19
  · have he : k=608+j.val := by dsimp [j]; omega
    exact he ▸ checked19 j
  by_cases h20 : k/32=20
  · have he : k=640+j.val := by dsimp [j]; omega
    exact he ▸ checked20 j
  by_cases h21 : k/32=21
  · have he : k=672+j.val := by dsimp [j]; omega
    exact he ▸ checked21 j
  by_cases h22 : k/32=22
  · have he : k=704+j.val := by dsimp [j]; omega
    exact he ▸ checked22 j
  by_cases h23 : k/32=23
  · have he : k=736+j.val := by dsimp [j]; omega
    exact he ▸ checked23 j
  by_cases h24 : k/32=24
  · have he : k=768+j.val := by dsimp [j]; omega
    exact he ▸ checked24 j
  by_cases h25 : k/32=25
  · have he : k=800+j.val := by dsimp [j]; omega
    exact he ▸ checked25 j
  by_cases h26 : k/32=26
  · have he : k=832+j.val := by dsimp [j]; omega
    exact he ▸ checked26 j
  by_cases h27 : k/32=27
  · have he : k=864+j.val := by dsimp [j]; omega
    exact he ▸ checked27 j
  by_cases h28 : k/32=28
  · have he : k=896+j.val := by dsimp [j]; omega
    exact he ▸ checked28 j
  by_cases h29 : k/32=29
  · have he : k=928+j.val := by dsimp [j]; omega
    exact he ▸ checked29 j
  by_cases h30 : k/32=30
  · have he : k=960+j.val := by dsimp [j]; omega
    exact he ▸ checked30 j
  by_cases h31 : k/32=31
  · have he : k=992+j.val := by dsimp [j]; omega
    exact he ▸ checked31 j
  have he : k=1024 := by omega
  rw [he]; exact checked32 0

def field (s : Array ℤ) (i j k : ℕ) : ℤ :=
  let sh := s[j]?.getD 0
  let val := getDigit radix bias (fixedDirection (index edges i sh)) k
  if sh<0 then -((-1)^k*val) else val

theorem field_eq (s : Array ℤ) (i j k : ℕ) : field s i j k=lookup directionTable s i j k := by
  let n := index edges i (s[j]?.getD 0)
  have hn : n<1025 := index_bound .. 
  have he : directionTable[n]?.getD 0=packedRow n := by simp [directionTable,hn]
  unfold field lookup
  dsimp only
  rw [fixedDirection_eq _ (index_bound ..),he]

end Grothendieck.Harmonic
