import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key512 : Flags.Key := .square 2 0 1000 [19,2,-401,2,76,-25,48,-401,48,-136,-59,123,74,123,-208,521,-345,74,-345,223]
theorem row512_agrees : matchesRow row512 key512 = true := by decide +kernel
def key513 : Flags.Key := .square 4 1 1000 [0,-456,456,0,0,332,-332,0,0,332,-332,0,0,-266,266,0]
theorem row513_agrees : matchesRow row513 key513 = true := by decide +kernel
def key514 : Flags.Key := .square 2 0 1000 [0,-54,222,54,0,0,-656,-222,656,0,0,-10,69,10,0,0,114,-69,-114,0]
theorem row514_agrees : matchesRow row514 key514 = true := by decide +kernel
def key515 : Flags.Key := .hereditary (.pattern 4 11 38839) 12
theorem row515_agrees : matchesRow row515 key515 = true := by decide +kernel
def key516 : Flags.Key := .hereditary (.pattern 4 12 40687) 12
theorem row516_agrees : matchesRow row516 key516 = true := by decide +kernel
def key517 : Flags.Key := .hereditary (.pattern 4 11 33869) 6
theorem row517_agrees : matchesRow row517 key517 = true := by decide +kernel
def key518 : Flags.Key := .square 2 1 1000 [385,44,4,44,-352,-128,-267,4,-267,8,-107,-319,-100,-319,134,-439,136,-100,136,287]
theorem row518_agrees : matchesRow row518 key518 = true := by decide +kernel
def key519 : Flags.Key := .square 2 1 1000 [0,-279,62,279,0,0,-107,-62,107,0,0,-428,432,428,0,0,193,-432,-193,0]
theorem row519_agrees : matchesRow row519 key519 = true := by decide +kernel
def key520 : Flags.Key := .square 2 0 1000 [-107,94,-18,94,-56,-178,-24,-18,-24,419,331,-30,-98,-30,97,-564,346,-98,346,-246]
theorem row520_agrees : matchesRow row520 key520 = true := by decide +kernel
def key521 : Flags.Key := .hereditary (.pattern 4 30 38769) 8
theorem row521_agrees : matchesRow row521 key521 = true := by decide +kernel
def key522 : Flags.Key := .hereditary (.pattern 4 15 10591) 6
theorem row522_agrees : matchesRow row522 key522 = true := by decide +kernel
def key523 : Flags.Key := .square 2 0 1000 [236,-148,-196,-148,-67,-133,126,-196,126,-220,-702,73,78,73,-174,52,268,78,268,-172]
theorem row523_agrees : matchesRow row523 key523 = true := by decide +kernel
def key524 : Flags.Key := .square 2 0 1000 [-103,1,-66,1,-25,76,63,-66,63,61,308,170,42,170,82,-681,389,42,389,-180]
theorem row524_agrees : matchesRow row524 key524 = true := by decide +kernel
def key525 : Flags.Key := .hereditary (.pattern 4 7 11459) 6
theorem row525_agrees : matchesRow row525 key525 = true := by decide +kernel
def key526 : Flags.Key := .hereditary (.pattern 4 31 61823) 10
theorem row526_agrees : matchesRow row526 key526 = true := by decide +kernel
def key527 : Flags.Key := .hereditary (.pattern 4 13 24471) 10
theorem row527_agrees : matchesRow row527 key527 = true := by decide +kernel
def key528 : Flags.Key := .square 2 1 1000 [-291,82,-99,82,240,-539,197,-99,197,-275,-206,251,100,251,-150,311,-188,100,-188,-58]
theorem row528_agrees : matchesRow row528 key528 = true := by decide +kernel
def key529 : Flags.Key := .hereditary (.pattern 4 13 8627) 6
theorem row529_agrees : matchesRow row529 key529 = true := by decide +kernel
def key530 : Flags.Key := .square 2 1 1000 [-317,-55,8,-55,335,32,-190,8,-190,32,-118,316,24,316,388,426,134,24,134,-353]
theorem row530_agrees : matchesRow row530 key530 = true := by decide +kernel
def key531 : Flags.Key := .hereditary (.pattern 4 13 33719) 8
theorem row531_agrees : matchesRow row531 key531 = true := by decide +kernel
def key532 : Flags.Key := .hereditary (.pattern 4 31 24895) 6
theorem row532_agrees : matchesRow row532 key532 = true := by decide +kernel
def key533 : Flags.Key := .hereditary (.pattern 4 15 10127) 8
theorem row533_agrees : matchesRow row533 key533 = true := by decide +kernel
def key534 : Flags.Key := .hereditary (.pattern 4 30 7091) 8
theorem row534_agrees : matchesRow row534 key534 = true := by decide +kernel
def key535 : Flags.Key := .hereditary (.pattern 4 31 28797) 6
theorem row535_agrees : matchesRow row535 key535 = true := by decide +kernel
def key536 : Flags.Key := .hereditary (.pattern 4 12 36591) 12
theorem row536_agrees : matchesRow row536 key536 = true := by decide +kernel
def key537 : Flags.Key := .hereditary (.pattern 4 63 6391) 6
theorem row537_agrees : matchesRow row537 key537 = true := by decide +kernel
def key538 : Flags.Key := .hereditary (.pattern 4 13 31095) 10
theorem row538_agrees : matchesRow row538 key538 = true := by decide +kernel
def key539 : Flags.Key := .square 0 0 1000 [-551,805,-38,-219]
theorem row539_agrees : matchesRow row539 key539 = true := by decide +kernel
def key540 : Flags.Key := .square 2 1 1000 [276,36,50,36,-257,286,-112,50,-112,262,162,-171,-147,-171,-296,-637,114,-147,114,166]
theorem row540_agrees : matchesRow row540 key540 = true := by decide +kernel
def key541 : Flags.Key := .hereditary (.pattern 4 31 11775) 10
theorem row541_agrees : matchesRow row541 key541 = true := by decide +kernel
def key542 : Flags.Key := .split (.pattern 4 31 61160) 50 false true true
theorem row542_agrees : matchesRow row542 key542 = true := by decide +kernel
def key543 : Flags.Key := .hereditary (.pattern 4 15 2751) 8
theorem row543_agrees : matchesRow row543 key543 = true := by decide +kernel
def key544 : Flags.Key := .hereditary (.pattern 4 31 15355) 10
theorem row544_agrees : matchesRow row544 key544 = true := by decide +kernel
def key545 : Flags.Key := .square 2 0 1000 [59,-77,-273,-77,-4,86,239,-273,239,-109,-191,206,96,206,66,-706,146,96,146,-129]
theorem row545_agrees : matchesRow row545 key545 = true := by decide +kernel
def key546 : Flags.Key := .hereditary (.pattern 4 11 26895) 6
theorem row546_agrees : matchesRow row546 key546 = true := by decide +kernel
def key547 : Flags.Key := .hereditary (.pattern 4 31 13661) 6
theorem row547_agrees : matchesRow row547 key547 = true := by decide +kernel
def key548 : Flags.Key := .hereditary (.pattern 4 15 32687) 12
theorem row548_agrees : matchesRow row548 key548 = true := by decide +kernel
def key549 : Flags.Key := .hereditary (.pattern 4 12 65257) 12
theorem row549_agrees : matchesRow row549 key549 = true := by decide +kernel
def key550 : Flags.Key := .hereditary (.pattern 4 15 2415) 6
theorem row550_agrees : matchesRow row550 key550 = true := by decide +kernel
def key551 : Flags.Key := .hereditary (.pattern 4 11 41851) 8
theorem row551_agrees : matchesRow row551 key551 = true := by decide +kernel
def key552 : Flags.Key := .hereditary (.pattern 4 30 33407) 8
theorem row552_agrees : matchesRow row552 key552 = true := by decide +kernel
def key553 : Flags.Key := .hereditary (.pattern 4 13 2391) 6
theorem row553_agrees : matchesRow row553 key553 = true := by decide +kernel
def key554 : Flags.Key := .hereditary (.pattern 4 15 56583) 8
theorem row554_agrees : matchesRow row554 key554 = true := by decide +kernel
def key555 : Flags.Key := .hereditary (.pattern 4 13 31159) 10
theorem row555_agrees : matchesRow row555 key555 = true := by decide +kernel
def key556 : Flags.Key := .hereditary (.pattern 4 11 11853) 6
theorem row556_agrees : matchesRow row556 key556 = true := by decide +kernel
def key557 : Flags.Key := .hereditary (.pattern 4 7 2999) 8
theorem row557_agrees : matchesRow row557 key557 = true := by decide +kernel
def key558 : Flags.Key := .hereditary (.pattern 4 3 12159) 12
theorem row558_agrees : matchesRow row558 key558 = true := by decide +kernel
def key559 : Flags.Key := .hereditary (.pattern 4 15 55149) 10
theorem row559_agrees : matchesRow row559 key559 = true := by decide +kernel
def key560 : Flags.Key := .hereditary (.pattern 4 30 2159) 6
theorem row560_agrees : matchesRow row560 key560 = true := by decide +kernel
def key561 : Flags.Key := .hereditary (.pattern 4 31 23211) 8
theorem row561_agrees : matchesRow row561 key561 = true := by decide +kernel
def key562 : Flags.Key := .hereditary (.pattern 4 31 13689) 6
theorem row562_agrees : matchesRow row562 key562 = true := by decide +kernel
def key563 : Flags.Key := .hereditary (.pattern 4 31 46423) 10
theorem row563_agrees : matchesRow row563 key563 = true := by decide +kernel
def key564 : Flags.Key := .hereditary (.pattern 4 13 63415) 12
theorem row564_agrees : matchesRow row564 key564 = true := by decide +kernel
def key565 : Flags.Key := .hereditary (.pattern 4 15 10207) 10
theorem row565_agrees : matchesRow row565 key565 = true := by decide +kernel
def key566 : Flags.Key := .hereditary (.pattern 4 15 26895) 6
theorem row566_agrees : matchesRow row566 key566 = true := by decide +kernel
def key567 : Flags.Key := .hereditary (.pattern 4 12 30577) 10
theorem row567_agrees : matchesRow row567 key567 = true := by decide +kernel
def key568 : Flags.Key := .hereditary (.pattern 4 63 16171) 6
theorem row568_agrees : matchesRow row568 key568 = true := by decide +kernel
def key569 : Flags.Key := .hereditary (.pattern 4 12 8191) 12
theorem row569_agrees : matchesRow row569 key569 = true := by decide +kernel
def key570 : Flags.Key := .hereditary (.pattern 4 11 36791) 12
theorem row570_agrees : matchesRow row570 key570 = true := by decide +kernel
def key571 : Flags.Key := .hereditary (.pattern 4 13 1647) 8
theorem row571_agrees : matchesRow row571 key571 = true := by decide +kernel
def key572 : Flags.Key := .hereditary (.pattern 4 13 9967) 10
theorem row572_agrees : matchesRow row572 key572 = true := by decide +kernel
def key573 : Flags.Key := .hereditary (.pattern 4 11 27151) 6
theorem row573_agrees : matchesRow row573 key573 = true := by decide +kernel
def key574 : Flags.Key := .hereditary (.pattern 4 15 16087) 10
theorem row574_agrees : matchesRow row574 key574 = true := by decide +kernel
def key575 : Flags.Key := .split (.pattern 4 31 43136) 25 false true true
theorem row575_agrees : matchesRow row575 key575 = true := by decide +kernel
end Reed.Bitmap
