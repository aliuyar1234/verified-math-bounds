import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key384 : Flags.Key := .square 2 1 1000 [533,-80,-4,-80,-409,166,-23,-4,-23,61,147,-291,-24,-291,-201,-486,44,-24,44,175]
theorem row384_agrees : matchesRow row384 key384 = true := by decide +kernel
def key385 : Flags.Key := .hereditary (.pattern 4 7 34411) 8
theorem row385_agrees : matchesRow row385 key385 = true := by decide +kernel
def key386 : Flags.Key := .hereditary (.pattern 4 3 43671) 8
theorem row386_agrees : matchesRow row386 key386 = true := by decide +kernel
def key387 : Flags.Key := .hereditary (.pattern 4 15 40887) 12
theorem row387_agrees : matchesRow row387 key387 = true := by decide +kernel
def key388 : Flags.Key := .hereditary (.pattern 4 15 65471) 14
theorem row388_agrees : matchesRow row388 key388 = true := by decide +kernel
def key389 : Flags.Key := .hereditary (.pattern 4 3 54485) 8
theorem row389_agrees : matchesRow row389 key389 = true := by decide +kernel
def key390 : Flags.Key := .hereditary (.pattern 4 30 42079) 8
theorem row390_agrees : matchesRow row390 key390 = true := by decide +kernel
def key391 : Flags.Key := .hereditary (.pattern 4 3 60011) 10
theorem row391_agrees : matchesRow row391 key391 = true := by decide +kernel
def key392 : Flags.Key := .hereditary (.pattern 4 7 5739) 8
theorem row392_agrees : matchesRow row392 key392 = true := by decide +kernel
def key393 : Flags.Key := .hereditary (.pattern 4 30 40947) 10
theorem row393_agrees : matchesRow row393 key393 = true := by decide +kernel
def key394 : Flags.Key := .hereditary (.pattern 4 15 8191) 12
theorem row394_agrees : matchesRow row394 key394 = true := by decide +kernel
def key395 : Flags.Key := .hereditary (.pattern 4 13 64551) 10
theorem row395_agrees : matchesRow row395 key395 = true := by decide +kernel
def key396 : Flags.Key := .hereditary (.pattern 4 30 46421) 8
theorem row396_agrees : matchesRow row396 key396 = true := by decide +kernel
def key397 : Flags.Key := .hereditary (.pattern 4 15 54613) 8
theorem row397_agrees : matchesRow row397 key397 = true := by decide +kernel
def key398 : Flags.Key := .hereditary (.pattern 4 13 12467) 6
theorem row398_agrees : matchesRow row398 key398 = true := by decide +kernel
def key399 : Flags.Key := .hereditary (.pattern 4 31 16363) 10
theorem row399_agrees : matchesRow row399 key399 = true := by decide +kernel
def key400 : Flags.Key := .hereditary (.pattern 4 7 39863) 10
theorem row400_agrees : matchesRow row400 key400 = true := by decide +kernel
def key401 : Flags.Key := .hereditary (.pattern 4 11 36395) 6
theorem row401_agrees : matchesRow row401 key401 = true := by decide +kernel
def key402 : Flags.Key := .hereditary (.pattern 4 11 28575) 12
theorem row402_agrees : matchesRow row402 key402 = true := by decide +kernel
def key403 : Flags.Key := .hereditary (.pattern 4 31 10495) 8
theorem row403_agrees : matchesRow row403 key403 = true := by decide +kernel
def key404 : Flags.Key := .hereditary (.pattern 4 13 65407) 14
theorem row404_agrees : matchesRow row404 key404 = true := by decide +kernel
def key405 : Flags.Key := .hereditary (.pattern 4 15 32703) 12
theorem row405_agrees : matchesRow row405 key405 = true := by decide +kernel
def key406 : Flags.Key := .hereditary (.pattern 4 3 27861) 8
theorem row406_agrees : matchesRow row406 key406 = true := by decide +kernel
def key407 : Flags.Key := .hereditary (.pattern 4 7 48323) 8
theorem row407_agrees : matchesRow row407 key407 = true := by decide +kernel
def key408 : Flags.Key := .hereditary (.pattern 4 11 59407) 6
theorem row408_agrees : matchesRow row408 key408 = true := by decide +kernel
def key409 : Flags.Key := .hereditary (.pattern 4 3 43991) 10
theorem row409_agrees : matchesRow row409 key409 = true := by decide +kernel
def key410 : Flags.Key := .hereditary (.pattern 4 15 32065) 6
theorem row410_agrees : matchesRow row410 key410 = true := by decide +kernel
def key411 : Flags.Key := .hereditary (.pattern 4 15 32727) 12
theorem row411_agrees : matchesRow row411 key411 = true := by decide +kernel
def key412 : Flags.Key := .hereditary (.pattern 4 30 7413) 8
theorem row412_agrees : matchesRow row412 key412 = true := by decide +kernel
def key413 : Flags.Key := .hereditary (.pattern 4 11 27179) 6
theorem row413_agrees : matchesRow row413 key413 = true := by decide +kernel
def key414 : Flags.Key := .hereditary (.pattern 4 12 65257) 10
theorem row414_agrees : matchesRow row414 key414 = true := by decide +kernel
def key415 : Flags.Key := .hereditary (.pattern 4 13 13235) 8
theorem row415_agrees : matchesRow row415 key415 = true := by decide +kernel
def key416 : Flags.Key := .hereditary (.pattern 4 15 893) 6
theorem row416_agrees : matchesRow row416 key416 = true := by decide +kernel
def key417 : Flags.Key := .hereditary (.pattern 4 13 12755) 6
theorem row417_agrees : matchesRow row417 key417 = true := by decide +kernel
def key418 : Flags.Key := .hereditary (.pattern 4 31 2783) 8
theorem row418_agrees : matchesRow row418 key418 = true := by decide +kernel
def key419 : Flags.Key := .hereditary (.pattern 4 11 43563) 6
theorem row419_agrees : matchesRow row419 key419 = true := by decide +kernel
def key420 : Flags.Key := .hereditary (.pattern 4 13 38871) 10
theorem row420_agrees : matchesRow row420 key420 = true := by decide +kernel
def key421 : Flags.Key := .hereditary (.pattern 4 13 1759) 8
theorem row421_agrees : matchesRow row421 key421 = true := by decide +kernel
def key422 : Flags.Key := .hereditary (.pattern 4 15 56677) 8
theorem row422_agrees : matchesRow row422 key422 = true := by decide +kernel
def key423 : Flags.Key := .hereditary (.pattern 4 7 7907) 8
theorem row423_agrees : matchesRow row423 key423 = true := by decide +kernel
def key424 : Flags.Key := .hereditary (.pattern 4 7 8119) 10
theorem row424_agrees : matchesRow row424 key424 = true := by decide +kernel
def key425 : Flags.Key := .hereditary (.pattern 4 13 4947) 6
theorem row425_agrees : matchesRow row425 key425 = true := by decide +kernel
def key426 : Flags.Key := .hereditary (.pattern 4 15 2423) 6
theorem row426_agrees : matchesRow row426 key426 = true := by decide +kernel
def key427 : Flags.Key := .hereditary (.pattern 4 31 25403) 6
theorem row427_agrees : matchesRow row427 key427 = true := by decide +kernel
def key428 : Flags.Key := .hereditary (.pattern 4 31 14579) 8
theorem row428_agrees : matchesRow row428 key428 = true := by decide +kernel
def key429 : Flags.Key := .hereditary (.pattern 2 0 15) 15
theorem row429_agrees : matchesRow row429 key429 = true := by decide +kernel
def key430 : Flags.Key := .square 4 30 1000 [0,263,263,568,-263,0,0,-138,-263,0,0,-138,-568,138,138,0]
theorem row430_agrees : matchesRow row430 key430 = true := by decide +kernel
def key431 : Flags.Key := .square 4 3 1000 [-411,-144,203,328,203,328,598,98,-62,234,30,-66,30,-66,277,-1]
theorem row431_agrees : matchesRow row431 key431 = true := by decide +kernel
def key432 : Flags.Key := .square 4 1 1000 [0,0,0,0,0,500,-500,0,0,-500,500,0,0,0,0,0]
theorem row432_agrees : matchesRow row432 key432 = true := by decide +kernel
def key433 : Flags.Key := .hereditary (.pattern 4 3 65151) 12
theorem row433_agrees : matchesRow row433 key433 = true := by decide +kernel
def key434 : Flags.Key := .square 4 30 1000 [0,-208,-208,637,208,0,0,60,208,0,0,60,-637,-60,-60,0]
theorem row434_agrees : matchesRow row434 key434 = true := by decide +kernel
def key435 : Flags.Key := .square 2 1 1000 [0,-126,-55,126,0,0,-192,55,192,0,0,-502,434,502,0,0,-66,-434,66,0]
theorem row435_agrees : matchesRow row435 key435 = true := by decide +kernel
def key436 : Flags.Key := .square 2 0 1000 [0,20,-238,-20,0,0,653,238,-653,0,0,110,-62,-110,0,0,-15,62,15,0]
theorem row436_agrees : matchesRow row436 key436 = true := by decide +kernel
def key437 : Flags.Key := .square 4 3 1000 [-268,212,-212,183,-212,183,662,-28,-468,67,-3,76,-3,76,214,84]
theorem row437_agrees : matchesRow row437 key437 = true := by decide +kernel
def key438 : Flags.Key := .square 2 1 1000 [0,-248,-18,248,0,0,-525,18,525,0,0,-380,124,380,0,0,52,-124,-52,0]
theorem row438_agrees : matchesRow row438 key438 = true := by decide +kernel
def key439 : Flags.Key := .square 4 3 1000 [240,192,223,-356,223,-356,-657,-12,-126,199,137,-107,137,-107,-25,-69]
theorem row439_agrees : matchesRow row439 key439 = true := by decide +kernel
def key440 : Flags.Key := .square 2 1 1000 [343,-59,-126,-59,-263,80,-74,-126,-74,138,21,-510,-46,-510,-197,260,215,-46,215,118]
theorem row440_agrees : matchesRow row440 key440 = true := by decide +kernel
def key441 : Flags.Key := .hereditary (.pattern 4 31 3039) 8
theorem row441_agrees : matchesRow row441 key441 = true := by decide +kernel
def key442 : Flags.Key := .hereditary (.pattern 4 3 50045) 10
theorem row442_agrees : matchesRow row442 key442 = true := by decide +kernel
def key443 : Flags.Key := .hereditary (.pattern 4 7 31937) 6
theorem row443_agrees : matchesRow row443 key443 = true := by decide +kernel
def key444 : Flags.Key := .square 4 3 1000 [-282,566,396,-39,396,-39,-203,213,296,-226,-8,149,-8,149,-13,112]
theorem row444_agrees : matchesRow row444 key444 = true := by decide +kernel
def key445 : Flags.Key := .square 2 1 1000 [0,-124,313,124,0,0,-164,-313,164,0,0,-581,58,581,0,0,137,-58,-137,0]
theorem row445_agrees : matchesRow row445 key445 = true := by decide +kernel
def key446 : Flags.Key := .hereditary (.pattern 4 12 65263) 14
theorem row446_agrees : matchesRow row446 key446 = true := by decide +kernel
def key447 : Flags.Key := .square 2 0 1000 [-226,159,143,159,-24,153,-44,143,-44,123,700,-136,-68,-136,344,-318,-87,-68,-87,209]
theorem row447_agrees : matchesRow row447 key447 = true := by decide +kernel
end Reed.Bitmap
