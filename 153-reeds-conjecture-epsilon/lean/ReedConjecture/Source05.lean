import ReedConjecture.Matrix
import ReedConjecture.Tables
namespace Reed.Bitmap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def key320 : Flags.Key := .hereditary (.pattern 4 11 39537) 6
theorem row320_agrees : matchesRow row320 key320 = true := by decide +kernel
def key321 : Flags.Key := .hereditary (.pattern 4 3 34711) 8
theorem row321_agrees : matchesRow row321 key321 = true := by decide +kernel
def key322 : Flags.Key := .hereditary (.pattern 4 15 38655) 12
theorem row322_agrees : matchesRow row322 key322 = true := by decide +kernel
def key323 : Flags.Key := .hereditary (.pattern 4 15 32399) 10
theorem row323_agrees : matchesRow row323 key323 = true := by decide +kernel
def key324 : Flags.Key := .hereditary (.pattern 4 12 44495) 10
theorem row324_agrees : matchesRow row324 key324 = true := by decide +kernel
def key325 : Flags.Key := .hereditary (.pattern 4 13 59327) 12
theorem row325_agrees : matchesRow row325 key325 = true := by decide +kernel
def key326 : Flags.Key := .hereditary (.pattern 4 31 30587) 8
theorem row326_agrees : matchesRow row326 key326 = true := by decide +kernel
def key327 : Flags.Key := .hereditary (.pattern 4 3 64727) 10
theorem row327_agrees : matchesRow row327 key327 = true := by decide +kernel
def key328 : Flags.Key := .hereditary (.pattern 4 3 12095) 10
theorem row328_agrees : matchesRow row328 key328 = true := by decide +kernel
def key329 : Flags.Key := .hereditary (.pattern 4 15 703) 8
theorem row329_agrees : matchesRow row329 key329 = true := by decide +kernel
def key330 : Flags.Key := .hereditary (.pattern 4 31 15839) 10
theorem row330_agrees : matchesRow row330 key330 = true := by decide +kernel
def key331 : Flags.Key := .hereditary (.pattern 4 31 24863) 6
theorem row331_agrees : matchesRow row331 key331 = true := by decide +kernel
def key332 : Flags.Key := .hereditary (.pattern 4 15 1023) 10
theorem row332_agrees : matchesRow row332 key332 = true := by decide +kernel
def key333 : Flags.Key := .hereditary (.pattern 4 12 7919) 10
theorem row333_agrees : matchesRow row333 key333 = true := by decide +kernel
def key334 : Flags.Key := .hereditary (.pattern 4 30 30037) 8
theorem row334_agrees : matchesRow row334 key334 = true := by decide +kernel
def key335 : Flags.Key := .hereditary (.pattern 4 13 7911) 10
theorem row335_agrees : matchesRow row335 key335 = true := by decide +kernel
def key336 : Flags.Key := .hereditary (.pattern 4 3 34347) 8
theorem row336_agrees : matchesRow row336 key336 = true := by decide +kernel
def key337 : Flags.Key := .hereditary (.pattern 4 7 33791) 10
theorem row337_agrees : matchesRow row337 key337 = true := by decide +kernel
def key338 : Flags.Key := .hereditary (.pattern 4 15 32671) 12
theorem row338_agrees : matchesRow row338 key338 = true := by decide +kernel
def key339 : Flags.Key := .hereditary (.pattern 4 11 60943) 6
theorem row339_agrees : matchesRow row339 key339 = true := by decide +kernel
def key340 : Flags.Key := .hereditary (.pattern 4 12 24407) 10
theorem row340_agrees : matchesRow row340 key340 = true := by decide +kernel
def key341 : Flags.Key := .hereditary (.pattern 4 31 12255) 10
theorem row341_agrees : matchesRow row341 key341 = true := by decide +kernel
def key342 : Flags.Key := .square 4 3 100 [-38,68,0,11,0,11,30,53,0,0,0,0,0,0,0,0]
theorem row342_agrees : matchesRow row342 key342 = true := by decide +kernel
def key343 : Flags.Key := .hereditary (.pattern 4 15 54653) 10
theorem row343_agrees : matchesRow row343 key343 = true := by decide +kernel
def key344 : Flags.Key := .square 2 0 1000 [0,7,-631,-7,0,0,38,631,-38,0,0,218,99,-218,0,0,-208,-99,208,0]
theorem row344_agrees : matchesRow row344 key344 = true := by decide +kernel
def key345 : Flags.Key := .square 4 3 1000 [-309,-203,144,289,144,289,547,30,206,191,-31,-198,-31,-198,440,-26]
theorem row345_agrees : matchesRow row345 key345 = true := by decide +kernel
def key346 : Flags.Key := .square 4 3 1000 [180,111,236,-156,236,-156,-681,-28,162,-411,-170,-67,-170,-67,-137,224]
theorem row346_agrees : matchesRow row346 key346 = true := by decide +kernel
def key347 : Flags.Key := .square 4 30 1000 [0,148,148,-675,-148,0,0,-25,-148,0,0,-25,675,25,25,0]
theorem row347_agrees : matchesRow row347 key347 = true := by decide +kernel
def key348 : Flags.Key := .square 2 1 1000 [0,214,25,-214,0,0,145,-25,-145,0,0,360,-546,-360,0,0,69,546,-69,0]
theorem row348_agrees : matchesRow row348 key348 = true := by decide +kernel
def key349 : Flags.Key := .square 2 1 1000 [0,-285,47,285,0,0,456,-47,-456,0,0,-71,307,71,0,0,330,-307,-330,0]
theorem row349_agrees : matchesRow row349 key349 = true := by decide +kernel
def key350 : Flags.Key := .hereditary (.pattern 4 31 14207) 8
theorem row350_agrees : matchesRow row350 key350 = true := by decide +kernel
def key351 : Flags.Key := .hereditary (.pattern 4 31 6009) 6
theorem row351_agrees : matchesRow row351 key351 = true := by decide +kernel
def key352 : Flags.Key := .hereditary (.pattern 4 7 831) 8
theorem row352_agrees : matchesRow row352 key352 = true := by decide +kernel
def key353 : Flags.Key := .square 2 0 1000 [158,-75,66,-75,-133,241,-168,66,-168,-548,-491,-41,-49,-41,191,441,80,-49,80,175]
theorem row353_agrees : matchesRow row353 key353 = true := by decide +kernel
def key354 : Flags.Key := .hereditary (.pattern 4 31 9565) 6
theorem row354_agrees : matchesRow row354 key354 = true := by decide +kernel
def key355 : Flags.Key := .square 2 1 1000 [351,103,-55,103,-370,-85,-46,-55,-46,-85,46,-395,-46,-395,-119,-501,-52,-46,-52,324]
theorem row355_agrees : matchesRow row355 key355 = true := by decide +kernel
def key356 : Flags.Key := .square 0 0 1000 [-576,813,-9,-88]
theorem row356_agrees : matchesRow row356 key356 = true := by decide +kernel
def key357 : Flags.Key := .hereditary (.pattern 4 11 44117) 6
theorem row357_agrees : matchesRow row357 key357 = true := by decide +kernel
def key358 : Flags.Key := .hereditary (.pattern 4 31 23999) 10
theorem row358_agrees : matchesRow row358 key358 = true := by decide +kernel
def key359 : Flags.Key := .hereditary (.pattern 4 12 3071) 10
theorem row359_agrees : matchesRow row359 key359 = true := by decide +kernel
def key360 : Flags.Key := .hereditary (.pattern 4 12 4095) 12
theorem row360_agrees : matchesRow row360 key360 = true := by decide +kernel
def key361 : Flags.Key := .hereditary (.pattern 4 7 12095) 10
theorem row361_agrees : matchesRow row361 key361 = true := by decide +kernel
def key362 : Flags.Key := .hereditary (.pattern 4 11 33647) 8
theorem row362_agrees : matchesRow row362 key362 = true := by decide +kernel
def key363 : Flags.Key := .hereditary (.pattern 4 15 32391) 10
theorem row363_agrees : matchesRow row363 key363 = true := by decide +kernel
def key364 : Flags.Key := .hereditary (.pattern 4 13 14319) 12
theorem row364_agrees : matchesRow row364 key364 = true := by decide +kernel
def key365 : Flags.Key := .hereditary (.pattern 4 3 38699) 8
theorem row365_agrees : matchesRow row365 key365 = true := by decide +kernel
def key366 : Flags.Key := .square 2 1 1000 [0,188,-122,-188,0,0,228,122,-228,0,0,517,-81,-517,0,0,-352,81,352,0]
theorem row366_agrees : matchesRow row366 key366 = true := by decide +kernel
def key367 : Flags.Key := .square 4 63 1000 [-247,324,324,10,324,10,10,-320,324,10,10,-320,10,-320,-320,332]
theorem row367_agrees : matchesRow row367 key367 = true := by decide +kernel
def key368 : Flags.Key := .hereditary (.pattern 4 31 29049) 6
theorem row368_agrees : matchesRow row368 key368 = true := by decide +kernel
def key369 : Flags.Key := .square 2 1 1000 [303,45,-101,45,-311,207,-60,-101,-60,-97,116,-72,-79,-72,252,-679,-215,-79,-215,273]
theorem row369_agrees : matchesRow row369 key369 = true := by decide +kernel
def key370 : Flags.Key := .hereditary (.pattern 4 13 9215) 10
theorem row370_agrees : matchesRow row370 key370 = true := by decide +kernel
def key371 : Flags.Key := .hereditary (.pattern 4 30 2303) 8
theorem row371_agrees : matchesRow row371 key371 = true := by decide +kernel
def key372 : Flags.Key := .hereditary (.pattern 4 13 63215) 12
theorem row372_agrees : matchesRow row372 key372 = true := by decide +kernel
def key373 : Flags.Key := .hereditary (.pattern 4 15 22897) 6
theorem row373_agrees : matchesRow row373 key373 = true := by decide +kernel
def key374 : Flags.Key := .square 2 0 1000 [42,-49,196,-49,88,260,-122,196,-122,-421,-134,-33,36,-33,47,394,-402,36,-402,362]
theorem row374_agrees : matchesRow row374 key374 = true := by decide +kernel
def key375 : Flags.Key := .square 2 1 1000 [-288,-41,17,-41,298,-194,126,17,126,-384,-132,137,99,137,61,686,-136,99,-136,-143]
theorem row375_agrees : matchesRow row375 key375 = true := by decide +kernel
def key376 : Flags.Key := .hereditary (.pattern 4 12 24397) 10
theorem row376_agrees : matchesRow row376 key376 = true := by decide +kernel
def key377 : Flags.Key := .hereditary (.pattern 4 31 7935) 10
theorem row377_agrees : matchesRow row377 key377 = true := by decide +kernel
def key378 : Flags.Key := .hereditary (.pattern 4 31 3823) 8
theorem row378_agrees : matchesRow row378 key378 = true := by decide +kernel
def key379 : Flags.Key := .hereditary (.pattern 4 7 7091) 8
theorem row379_agrees : matchesRow row379 key379 = true := by decide +kernel
def key380 : Flags.Key := .square 0 0 1000 [552,-815,175,-14]
theorem row380_agrees : matchesRow row380 key380 = true := by decide +kernel
def key381 : Flags.Key := .hereditary (.pattern 4 11 32767) 14
theorem row381_agrees : matchesRow row381 key381 = true := by decide +kernel
def key382 : Flags.Key := .hereditary (.pattern 4 15 63419) 12
theorem row382_agrees : matchesRow row382 key382 = true := by decide +kernel
def key383 : Flags.Key := .hereditary (.pattern 4 31 32655) 10
theorem row383_agrees : matchesRow row383 key383 = true := by decide +kernel
end Reed.Bitmap
