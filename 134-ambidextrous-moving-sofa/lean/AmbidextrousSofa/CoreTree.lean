import AmbidextrousSofa.CoreEvents.Batch00
import AmbidextrousSofa.CoreEvents.Batch01
import AmbidextrousSofa.CoreEvents.Batch02
import AmbidextrousSofa.CoreEvents.Batch03
import AmbidextrousSofa.CoreEvents.Batch04
import AmbidextrousSofa.CoreEvents.Batch05
import AmbidextrousSofa.CoreEvents.Batch06
import AmbidextrousSofa.CoreEvents.Batch07
import AmbidextrousSofa.CoreEvents.Batch08
import AmbidextrousSofa.CoreEvents.Batch09
import AmbidextrousSofa.CoreEvents.Batch10
import AmbidextrousSofa.CoreEvents.Batch11
import AmbidextrousSofa.CoreEvents.Batch12
import AmbidextrousSofa.CoreEvents.Batch13
import AmbidextrousSofa.CoreEvents.Batch14
import AmbidextrousSofa.CoreEvents.Batch15
import AmbidextrousSofa.CoreEvents.Batch16
import AmbidextrousSofa.CoreEvents.Batch17
import AmbidextrousSofa.CoreEvents.Batch18
import AmbidextrousSofa.CoreEvents.Batch19
import AmbidextrousSofa.CoreEvents.Batch20
import AmbidextrousSofa.CoreEvents.Batch21
import AmbidextrousSofa.CoreEvents.Batch22
import AmbidextrousSofa.CoreEvents.Batch23
import AmbidextrousSofa.CoreEvents.Batch24
import AmbidextrousSofa.CoreEvents.Batch25
import AmbidextrousSofa.CoreEvents.Batch26
import AmbidextrousSofa.CoreEvents.Batch27
import AmbidextrousSofa.CoreEvents.Batch28
import AmbidextrousSofa.CoreEvents.Batch29
import AmbidextrousSofa.CoreEvents.Batch30
import AmbidextrousSofa.CoreEvents.Batch31
import AmbidextrousSofa.CoreEvents.Batch32
import AmbidextrousSofa.CoreEvents.Batch33
import AmbidextrousSofa.CoreEvents.Batch34
import AmbidextrousSofa.CoreEvents.Batch35
import AmbidextrousSofa.CoreEvents.Batch36
import AmbidextrousSofa.CoreEvents.Batch37
import AmbidextrousSofa.CoreEvents.Batch38
import AmbidextrousSofa.CoreEvents.Batch39
import AmbidextrousSofa.CoreEvents.Batch40
import AmbidextrousSofa.CoreEvents.Batch41
import AmbidextrousSofa.CoreEvents.Batch42
import AmbidextrousSofa.CoreEvents.Batch43
import AmbidextrousSofa.CoreEvents.Batch44
import AmbidextrousSofa.CoreEvents.Batch45
import AmbidextrousSofa.CoreEvents.Batch46
import AmbidextrousSofa.CoreEvents.Batch47
import AmbidextrousSofa.CoreEvents.Batch48
import AmbidextrousSofa.CoreEvents.Batch49
import AmbidextrousSofa.CoreEvents.Batch50
import AmbidextrousSofa.CoreEvents.Batch51
import AmbidextrousSofa.CoreEvents.Batch52
import AmbidextrousSofa.CoreEvents.Batch53
import AmbidextrousSofa.CoreEvents.Batch54
import AmbidextrousSofa.CoreEvents.Batch55
import AmbidextrousSofa.CoreEvents.Batch56
import AmbidextrousSofa.CoreEvents.Batch57

namespace AmbidextrousSofa.Radix.CoreTree

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem impossible285 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s285) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event285 hs rows285 9265 query285

theorem impossible284 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s284) (coreValues (coreColumn ps z))) : False := by
  exact impossible285 w (coreNext w physicalCatalog event284 hs rows284 ids284 query284 progress284)

theorem impossible283 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s283) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event283 hs rows283 9224 query283

theorem impossible282 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s282) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event282 hs rows282 9223 query282

theorem impossible281 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s281) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1473605) left281 right281 with hl | hr
  · exact impossible282 w hl
  · exact impossible283 w hr

theorem impossible280 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s280) (coreValues (coreColumn ps z))) : False := by
  exact impossible281 w (coreNext w physicalCatalog event280 hs rows280 ids280 query280 progress280)

theorem impossible279 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s279) (coreValues (coreColumn ps z))) : False := by
  exact impossible280 w (coreNext w physicalCatalog event279 hs rows279 ids279 query279 progress279)

theorem impossible278 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s278) (coreValues (coreColumn ps z))) : False := by
  exact impossible279 w (coreNext w physicalCatalog event278 hs rows278 ids278 query278 progress278)

theorem impossible277 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s277) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event277 hs rows277 9124 query277

theorem impossible276 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s276) (coreValues (coreColumn ps z))) : False := by
  exact impossible277 w (coreNext w physicalCatalog event276 hs rows276 ids276 query276 progress276)

theorem impossible275 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s275) (coreValues (coreColumn ps z))) : False := by
  exact impossible276 w (coreNext w physicalCatalog event275 hs rows275 ids275 query275 progress275)

theorem impossible274 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s274) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event274 hs rows274 9057 query274

theorem impossible273 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s273) (coreValues (coreColumn ps z))) : False := by
  exact impossible274 w (coreNext w physicalCatalog event273 hs rows273 ids273 query273 progress273)

theorem impossible272 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s272) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event272 hs rows272 9013 query272

theorem impossible271 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s271) (coreValues (coreColumn ps z))) : False := by
  exact impossible272 w (coreNext w physicalCatalog event271 hs rows271 ids271 query271 progress271)

theorem impossible270 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s270) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1474303) left270 right270 with hl | hr
  · exact impossible271 w hl
  · exact impossible273 w hr

theorem impossible269 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s269) (coreValues (coreColumn ps z))) : False := by
  exact impossible270 w (coreNext w physicalCatalog event269 hs rows269 ids269 query269 progress269)

theorem impossible268 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s268) (coreValues (coreColumn ps z))) : False := by
  exact impossible269 w (coreNext w physicalCatalog event268 hs rows268 ids268 query268 progress268)

theorem impossible267 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s267) (coreValues (coreColumn ps z))) : False := by
  exact impossible268 w (coreNext w physicalCatalog event267 hs rows267 ids267 query267 progress267)

theorem impossible266 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s266) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event266 hs rows266 8871 query266

theorem impossible265 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s265) (coreValues (coreColumn ps z))) : False := by
  exact impossible266 w (coreNext w physicalCatalog event265 hs rows265 ids265 query265 progress265)

theorem impossible264 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s264) (coreValues (coreColumn ps z))) : False := by
  exact impossible265 w (coreNext w physicalCatalog event264 hs rows264 ids264 query264 progress264)

theorem impossible263 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s263) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event263 hs rows263 8803 query263

theorem impossible262 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s262) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event262 hs rows262 8802 query262

theorem impossible261 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s261) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (3648) left261 right261 with hl | hr
  · exact impossible262 w hl
  · exact impossible263 w hr

theorem impossible260 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s260) (coreValues (coreColumn ps z))) : False := by
  exact impossible261 w (coreNext w physicalCatalog event260 hs rows260 ids260 query260 progress260)

theorem impossible259 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s259) (coreValues (coreColumn ps z))) : False := by
  exact impossible260 w (coreNext w physicalCatalog event259 hs rows259 ids259 query259 progress259)

theorem impossible258 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s258) (coreValues (coreColumn ps z))) : False := by
  exact impossible259 w (coreNext w physicalCatalog event258 hs rows258 ids258 query258 progress258)

theorem impossible257 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s257) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event257 hs rows257 8702 query257

theorem impossible256 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s256) (coreValues (coreColumn ps z))) : False := by
  exact impossible257 w (coreNext w physicalCatalog event256 hs rows256 ids256 query256 progress256)

theorem impossible255 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s255) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event255 hs rows255 8660 query255

theorem impossible254 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s254) (coreValues (coreColumn ps z))) : False := by
  exact impossible255 w (coreNext w physicalCatalog event254 hs rows254 ids254 query254 progress254)

theorem impossible253 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s253) (coreValues (coreColumn ps z))) : False := by
  exact impossible254 w (coreNext w physicalCatalog event253 hs rows253 ids253 query253 progress253)

theorem impossible252 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s252) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1472199) left252 right252 with hl | hr
  · exact impossible253 w hl
  · exact impossible256 w hr

theorem impossible251 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s251) (coreValues (coreColumn ps z))) : False := by
  exact impossible252 w (coreNext w physicalCatalog event251 hs rows251 ids251 query251 progress251)

theorem impossible250 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s250) (coreValues (coreColumn ps z))) : False := by
  exact impossible251 w (coreNext w physicalCatalog event250 hs rows250 ids250 query250 progress250)

theorem impossible249 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s249) (coreValues (coreColumn ps z))) : False := by
  exact impossible250 w (coreNext w physicalCatalog event249 hs rows249 ids249 query249 progress249)

theorem impossible248 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s248) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (2432) left248 right248 with hl | hr
  · exact impossible249 w hl
  · exact impossible258 w hr

theorem impossible247 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s247) (coreValues (coreColumn ps z))) : False := by
  exact impossible248 w (coreNext w physicalCatalog event247 hs rows247 ids247 query247 progress247)

theorem impossible246 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s246) (coreValues (coreColumn ps z))) : False := by
  exact impossible247 w (coreNext w physicalCatalog event246 hs rows246 ids246 query246 progress246)

theorem impossible245 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s245) (coreValues (coreColumn ps z))) : False := by
  exact impossible246 w (coreNext w physicalCatalog event245 hs rows245 ids245 query245 progress245)

theorem impossible244 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s244) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1475983) left244 right244 with hl | hr
  · exact impossible245 w hl
  · exact impossible264 w hr

theorem impossible243 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s243) (coreValues (coreColumn ps z))) : False := by
  exact impossible244 w (coreNext w physicalCatalog event243 hs rows243 ids243 query243 progress243)

theorem impossible242 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s242) (coreValues (coreColumn ps z))) : False := by
  exact impossible243 w (coreNext w physicalCatalog event242 hs rows242 ids242 query242 progress242)

theorem impossible241 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s241) (coreValues (coreColumn ps z))) : False := by
  exact impossible242 w (coreNext w physicalCatalog event241 hs rows241 ids241 query241 progress241)

theorem impossible240 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s240) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (4865) left240 right240 with hl | hr
  · exact impossible241 w hl
  · exact impossible267 w hr

theorem impossible239 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s239) (coreValues (coreColumn ps z))) : False := by
  exact impossible240 w (coreNext w physicalCatalog event239 hs rows239 ids239 query239 progress239)

theorem impossible238 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s238) (coreValues (coreColumn ps z))) : False := by
  exact impossible239 w (coreNext w physicalCatalog event238 hs rows238 ids238 query238 progress238)

theorem impossible237 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s237) (coreValues (coreColumn ps z))) : False := by
  exact impossible238 w (coreNext w physicalCatalog event237 hs rows237 ids237 query237 progress237)

theorem impossible236 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s236) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1483551) left236 right236 with hl | hr
  · exact impossible237 w hl
  · exact impossible275 w hr

theorem impossible235 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s235) (coreValues (coreColumn ps z))) : False := by
  exact impossible236 w (coreNext w physicalCatalog event235 hs rows235 ids235 query235 progress235)

theorem impossible234 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s234) (coreValues (coreColumn ps z))) : False := by
  exact impossible235 w (coreNext w physicalCatalog event234 hs rows234 ids234 query234 progress234)

theorem impossible233 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s233) (coreValues (coreColumn ps z))) : False := by
  exact impossible234 w (coreNext w physicalCatalog event233 hs rows233 ids233 query233 progress233)

theorem impossible232 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s232) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (9730) left232 right232 with hl | hr
  · exact impossible233 w hl
  · exact impossible278 w hr

theorem impossible231 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s231) (coreValues (coreColumn ps z))) : False := by
  exact impossible232 w (coreNext w physicalCatalog event231 hs rows231 ids231 query231 progress231)

theorem impossible230 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s230) (coreValues (coreColumn ps z))) : False := by
  exact impossible231 w (coreNext w physicalCatalog event230 hs rows230 ids230 query230 progress230)

theorem impossible229 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s229) (coreValues (coreColumn ps z))) : False := by
  exact impossible230 w (coreNext w physicalCatalog event229 hs rows229 ids229 query229 progress229)

theorem impossible228 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s228) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1506238) left228 right228 with hl | hr
  · exact impossible229 w hl
  · exact impossible284 w hr

theorem impossible227 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s227) (coreValues (coreColumn ps z))) : False := by
  exact impossible228 w (coreNext w physicalCatalog event227 hs rows227 ids227 query227 progress227)

theorem impossible226 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s226) (coreValues (coreColumn ps z))) : False := by
  exact impossible227 w (coreNext w physicalCatalog event226 hs rows226 ids226 query226 progress226)

theorem impossible225 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s225) (coreValues (coreColumn ps z))) : False := by
  exact impossible226 w (coreNext w physicalCatalog event225 hs rows225 ids225 query225 progress225)

theorem impossible224 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s224) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event224 hs rows224 7913 query224

theorem impossible223 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s223) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event223 hs rows223 7912 query223

theorem impossible222 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s222) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1462651) left222 right222 with hl | hr
  · exact impossible223 w hl
  · exact impossible224 w hr

theorem impossible221 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s221) (coreValues (coreColumn ps z))) : False := by
  exact impossible222 w (coreNext w physicalCatalog event221 hs rows221 ids221 query221 progress221)

theorem impossible220 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s220) (coreValues (coreColumn ps z))) : False := by
  exact impossible221 w (coreNext w physicalCatalog event220 hs rows220 ids220 query220 progress220)

theorem impossible219 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s219) (coreValues (coreColumn ps z))) : False := by
  exact impossible220 w (coreNext w physicalCatalog event219 hs rows219 ids219 query219 progress219)

theorem impossible218 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s218) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event218 hs rows218 7813 query218

theorem impossible217 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s217) (coreValues (coreColumn ps z))) : False := by
  exact impossible218 w (coreNext w physicalCatalog event217 hs rows217 ids217 query217 progress217)

theorem impossible216 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s216) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event216 hs rows216 7770 query216

theorem impossible215 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s215) (coreValues (coreColumn ps z))) : False := by
  exact impossible216 w (coreNext w physicalCatalog event215 hs rows215 ids215 query215 progress215)

theorem impossible214 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s214) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (6169) left214 right214 with hl | hr
  · exact impossible215 w hl
  · exact impossible217 w hr

theorem impossible213 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s213) (coreValues (coreColumn ps z))) : False := by
  exact impossible214 w (coreNext w physicalCatalog event213 hs rows213 ids213 query213 progress213)

theorem impossible212 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s212) (coreValues (coreColumn ps z))) : False := by
  exact impossible213 w (coreNext w physicalCatalog event212 hs rows212 ids212 query212 progress212)

theorem impossible211 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s211) (coreValues (coreColumn ps z))) : False := by
  exact impossible212 w (coreNext w physicalCatalog event211 hs rows211 ids211 query211 progress211)

theorem impossible210 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s210) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event210 hs rows210 7627 query210

theorem impossible209 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s209) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event209 hs rows209 7626 query209

theorem impossible208 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s208) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1457946) left208 right208 with hl | hr
  · exact impossible209 w hl
  · exact impossible210 w hr

theorem impossible207 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s207) (coreValues (coreColumn ps z))) : False := by
  exact impossible208 w (coreNext w physicalCatalog event207 hs rows207 ids207 query207 progress207)

theorem impossible206 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s206) (coreValues (coreColumn ps z))) : False := by
  exact impossible207 w (coreNext w physicalCatalog event206 hs rows206 ids206 query206 progress206)

theorem impossible205 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s205) (coreValues (coreColumn ps z))) : False := by
  exact impossible206 w (coreNext w physicalCatalog event205 hs rows205 ids205 query205 progress205)

theorem impossible204 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s204) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1460228) left204 right204 with hl | hr
  · exact impossible205 w hl
  · exact impossible211 w hr

theorem impossible203 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s203) (coreValues (coreColumn ps z))) : False := by
  exact impossible204 w (coreNext w physicalCatalog event203 hs rows203 ids203 query203 progress203)

theorem impossible202 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s202) (coreValues (coreColumn ps z))) : False := by
  exact impossible203 w (coreNext w physicalCatalog event202 hs rows202 ids202 query202 progress202)

theorem impossible201 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s201) (coreValues (coreColumn ps z))) : False := by
  exact impossible202 w (coreNext w physicalCatalog event201 hs rows201 ids201 query201 progress201)

theorem impossible200 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s200) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event200 hs rows200 7425 query200

theorem impossible199 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s199) (coreValues (coreColumn ps z))) : False := by
  exact impossible200 w (coreNext w physicalCatalog event199 hs rows199 ids199 query199 progress199)

theorem impossible198 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s198) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event198 hs rows198 7380 query198

theorem impossible197 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s197) (coreValues (coreColumn ps z))) : False := by
  exact impossible198 w (coreNext w physicalCatalog event197 hs rows197 ids197 query197 progress197)

theorem impossible196 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s196) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (3124) left196 right196 with hl | hr
  · exact impossible197 w hl
  · exact impossible199 w hr

theorem impossible195 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s195) (coreValues (coreColumn ps z))) : False := by
  exact impossible196 w (coreNext w physicalCatalog event195 hs rows195 ids195 query195 progress195)

theorem impossible194 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s194) (coreValues (coreColumn ps z))) : False := by
  exact impossible195 w (coreNext w physicalCatalog event194 hs rows194 ids194 query194 progress194)

theorem impossible193 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s193) (coreValues (coreColumn ps z))) : False := by
  exact impossible194 w (coreNext w physicalCatalog event193 hs rows193 ids193 query193 progress193)

theorem impossible192 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s192) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event192 hs rows192 7239 query192

theorem impossible191 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s191) (coreValues (coreColumn ps z))) : False := by
  exact impossible192 w (coreNext w physicalCatalog event191 hs rows191 ids191 query191 progress191)

theorem impossible190 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s190) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event190 hs rows190 7193 query190

theorem impossible189 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s189) (coreValues (coreColumn ps z))) : False := by
  exact impossible190 w (coreNext w physicalCatalog event189 hs rows189 ids189 query189 progress189)

theorem impossible188 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s188) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (3124) left188 right188 with hl | hr
  · exact impossible189 w hl
  · exact impossible191 w hr

theorem impossible187 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s187) (coreValues (coreColumn ps z))) : False := by
  exact impossible188 w (coreNext w physicalCatalog event187 hs rows187 ids187 query187 progress187)

theorem impossible186 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s186) (coreValues (coreColumn ps z))) : False := by
  exact impossible187 w (coreNext w physicalCatalog event186 hs rows186 ids186 query186 progress186)

theorem impossible185 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s185) (coreValues (coreColumn ps z))) : False := by
  exact impossible186 w (coreNext w physicalCatalog event185 hs rows185 ids185 query185 progress185)

theorem impossible184 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s184) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1463940) left184 right184 with hl | hr
  · exact impossible185 w hl
  · exact impossible193 w hr

theorem impossible183 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s183) (coreValues (coreColumn ps z))) : False := by
  exact impossible184 w (coreNext w physicalCatalog event183 hs rows183 ids183 query183 progress183)

theorem impossible182 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s182) (coreValues (coreColumn ps z))) : False := by
  exact impossible183 w (coreNext w physicalCatalog event182 hs rows182 ids182 query182 progress182)

theorem impossible181 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s181) (coreValues (coreColumn ps z))) : False := by
  exact impossible182 w (coreNext w physicalCatalog event181 hs rows181 ids181 query181 progress181)

theorem impossible180 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s180) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event180 hs rows180 6957 query180

theorem impossible179 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s179) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event179 hs rows179 6956 query179

theorem impossible178 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s178) (coreValues (coreColumn ps z))) : False := by
  exact impossible179 w (coreNext w physicalCatalog event178 hs rows178 ids178 query178 progress178)

theorem impossible177 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s177) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (1562) left177 right177 with hl | hr
  · exact impossible178 w hl
  · exact impossible180 w hr

theorem impossible176 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s176) (coreValues (coreColumn ps z))) : False := by
  exact impossible177 w (coreNext w physicalCatalog event176 hs rows176 ids176 query176 progress176)

theorem impossible175 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s175) (coreValues (coreColumn ps z))) : False := by
  exact impossible176 w (coreNext w physicalCatalog event175 hs rows175 ids175 query175 progress175)

theorem impossible174 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s174) (coreValues (coreColumn ps z))) : False := by
  exact impossible175 w (coreNext w physicalCatalog event174 hs rows174 ids174 query174 progress174)

theorem impossible173 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s173) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event173 hs rows173 6820 query173

theorem impossible172 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s172) (coreValues (coreColumn ps z))) : False := by
  exact impossible173 w (coreNext w physicalCatalog event172 hs rows172 ids172 query172 progress172)

theorem impossible171 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s171) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event171 hs rows171 6777 query171

theorem impossible170 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s170) (coreValues (coreColumn ps z))) : False := by
  exact impossible171 w (coreNext w physicalCatalog event170 hs rows170 ids170 query170 progress170)

theorem impossible169 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s169) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (1562) left169 right169 with hl | hr
  · exact impossible170 w hl
  · exact impossible172 w hr

theorem impossible168 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s168) (coreValues (coreColumn ps z))) : False := by
  exact impossible169 w (coreNext w physicalCatalog event168 hs rows168 ids168 query168 progress168)

theorem impossible167 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s167) (coreValues (coreColumn ps z))) : False := by
  exact impossible168 w (coreNext w physicalCatalog event167 hs rows167 ids167 query167 progress167)

theorem impossible166 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s166) (coreValues (coreColumn ps z))) : False := by
  exact impossible167 w (coreNext w physicalCatalog event166 hs rows166 ids166 query166 progress166)

theorem impossible165 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s165) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1466178) left165 right165 with hl | hr
  · exact impossible166 w hl
  · exact impossible174 w hr

theorem impossible164 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s164) (coreValues (coreColumn ps z))) : False := by
  exact impossible165 w (coreNext w physicalCatalog event164 hs rows164 ids164 query164 progress164)

theorem impossible163 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s163) (coreValues (coreColumn ps z))) : False := by
  exact impossible164 w (coreNext w physicalCatalog event163 hs rows163 ids163 query163 progress163)

theorem impossible162 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s162) (coreValues (coreColumn ps z))) : False := by
  exact impossible163 w (coreNext w physicalCatalog event162 hs rows162 ids162 query162 progress162)

theorem impossible161 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s161) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event161 hs rows161 6542 query161

theorem impossible160 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s160) (coreValues (coreColumn ps z))) : False := by
  exact impossible161 w (coreNext w physicalCatalog event160 hs rows160 ids160 query160 progress160)

theorem impossible159 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s159) (coreValues (coreColumn ps z))) : False := by
  exact impossible160 w (coreNext w physicalCatalog event159 hs rows159 ids159 query159 progress159)

theorem impossible158 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s158) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event158 hs rows158 6471 query158

theorem impossible157 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s157) (coreValues (coreColumn ps z))) : False := by
  exact impossible158 w (coreNext w physicalCatalog event157 hs rows157 ids157 query157 progress157)

theorem impossible156 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s156) (coreValues (coreColumn ps z))) : False := by
  exact impossible157 w (coreNext w physicalCatalog event156 hs rows156 ids156 query156 progress156)

theorem impossible155 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s155) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (520) left155 right155 with hl | hr
  · exact impossible156 w hl
  · exact impossible159 w hr

theorem impossible154 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s154) (coreValues (coreColumn ps z))) : False := by
  exact impossible155 w (coreNext w physicalCatalog event154 hs rows154 ids154 query154 progress154)

theorem impossible153 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s153) (coreValues (coreColumn ps z))) : False := by
  exact impossible154 w (coreNext w physicalCatalog event153 hs rows153 ids153 query153 progress153)

theorem impossible152 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s152) (coreValues (coreColumn ps z))) : False := by
  exact impossible153 w (coreNext w physicalCatalog event152 hs rows152 ids152 query152 progress152)

theorem impossible151 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s151) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event151 hs rows151 6301 query151

theorem impossible150 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s150) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event150 hs rows150 6300 query150

theorem impossible149 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s149) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1465059) left149 right149 with hl | hr
  · exact impossible150 w hl
  · exact impossible151 w hr

theorem impossible148 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s148) (coreValues (coreColumn ps z))) : False := by
  exact impossible149 w (coreNext w physicalCatalog event148 hs rows148 ids148 query148 progress148)

theorem impossible147 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s147) (coreValues (coreColumn ps z))) : False := by
  exact impossible148 w (coreNext w physicalCatalog event147 hs rows147 ids147 query147 progress147)

theorem impossible146 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s146) (coreValues (coreColumn ps z))) : False := by
  exact impossible147 w (coreNext w physicalCatalog event146 hs rows146 ids146 query146 progress146)

theorem impossible145 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s145) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event145 hs rows145 6202 query145

theorem impossible144 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s144) (coreValues (coreColumn ps z))) : False := by
  exact impossible145 w (coreNext w physicalCatalog event144 hs rows144 ids144 query144 progress144)

theorem impossible143 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s143) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event143 hs rows143 6164 query143

theorem impossible142 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s142) (coreValues (coreColumn ps z))) : False := by
  exact impossible143 w (coreNext w physicalCatalog event142 hs rows142 ids142 query142 progress142)

theorem impossible141 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s141) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1465059) left141 right141 with hl | hr
  · exact impossible142 w hl
  · exact impossible144 w hr

theorem impossible140 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s140) (coreValues (coreColumn ps z))) : False := by
  exact impossible141 w (coreNext w physicalCatalog event140 hs rows140 ids140 query140 progress140)

theorem impossible139 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s139) (coreValues (coreColumn ps z))) : False := by
  exact impossible140 w (coreNext w physicalCatalog event139 hs rows139 ids139 query139 progress139)

theorem impossible138 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s138) (coreValues (coreColumn ps z))) : False := by
  exact impossible139 w (coreNext w physicalCatalog event138 hs rows138 ids138 query138 progress138)

theorem impossible137 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s137) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (520) left137 right137 with hl | hr
  · exact impossible138 w hl
  · exact impossible146 w hr

theorem impossible136 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s136) (coreValues (coreColumn ps z))) : False := by
  exact impossible137 w (coreNext w physicalCatalog event136 hs rows136 ids136 query136 progress136)

theorem impossible135 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s135) (coreValues (coreColumn ps z))) : False := by
  exact impossible136 w (coreNext w physicalCatalog event135 hs rows135 ids135 query135 progress135)

theorem impossible134 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s134) (coreValues (coreColumn ps z))) : False := by
  exact impossible135 w (coreNext w physicalCatalog event134 hs rows134 ids134 query134 progress134)

theorem impossible133 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s133) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1466178) left133 right133 with hl | hr
  · exact impossible134 w hl
  · exact impossible152 w hr

theorem impossible132 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s132) (coreValues (coreColumn ps z))) : False := by
  exact impossible133 w (coreNext w physicalCatalog event132 hs rows132 ids132 query132 progress132)

theorem impossible131 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s131) (coreValues (coreColumn ps z))) : False := by
  exact impossible132 w (coreNext w physicalCatalog event131 hs rows131 ids131 query131 progress131)

theorem impossible130 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s130) (coreValues (coreColumn ps z))) : False := by
  exact impossible131 w (coreNext w physicalCatalog event130 hs rows130 ids130 query130 progress130)

theorem impossible129 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s129) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (1041) left129 right129 with hl | hr
  · exact impossible130 w hl
  · exact impossible162 w hr

theorem impossible128 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s128) (coreValues (coreColumn ps z))) : False := by
  exact impossible129 w (coreNext w physicalCatalog event128 hs rows128 ids128 query128 progress128)

theorem impossible127 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s127) (coreValues (coreColumn ps z))) : False := by
  exact impossible128 w (coreNext w physicalCatalog event127 hs rows127 ids127 query127 progress127)

theorem impossible126 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s126) (coreValues (coreColumn ps z))) : False := by
  exact impossible127 w (coreNext w physicalCatalog event126 hs rows126 ids126 query126 progress126)

theorem impossible125 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s125) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event125 hs rows125 5745 query125

theorem impossible124 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s124) (coreValues (coreColumn ps z))) : False := by
  exact impossible125 w (coreNext w physicalCatalog event124 hs rows124 ids124 query124 progress124)

theorem impossible123 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s123) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event123 hs rows123 5701 query123

theorem impossible122 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s122) (coreValues (coreColumn ps z))) : False := by
  exact impossible123 w (coreNext w physicalCatalog event122 hs rows122 ids122 query122 progress122)

theorem impossible121 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s121) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (1562) left121 right121 with hl | hr
  · exact impossible122 w hl
  · exact impossible124 w hr

theorem impossible120 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s120) (coreValues (coreColumn ps z))) : False := by
  exact impossible121 w (coreNext w physicalCatalog event120 hs rows120 ids120 query120 progress120)

theorem impossible119 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s119) (coreValues (coreColumn ps z))) : False := by
  exact impossible120 w (coreNext w physicalCatalog event119 hs rows119 ids119 query119 progress119)

theorem impossible118 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s118) (coreValues (coreColumn ps z))) : False := by
  exact impossible119 w (coreNext w physicalCatalog event118 hs rows118 ids118 query118 progress118)

theorem impossible117 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s117) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event117 hs rows117 5559 query117

theorem impossible116 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s116) (coreValues (coreColumn ps z))) : False := by
  exact impossible117 w (coreNext w physicalCatalog event116 hs rows116 ids116 query116 progress116)

theorem impossible115 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s115) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event115 hs rows115 5516 query115

theorem impossible114 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s114) (coreValues (coreColumn ps z))) : False := by
  exact impossible115 w (coreNext w physicalCatalog event114 hs rows114 ids114 query114 progress114)

theorem impossible113 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s113) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (1562) left113 right113 with hl | hr
  · exact impossible114 w hl
  · exact impossible116 w hr

theorem impossible112 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s112) (coreValues (coreColumn ps z))) : False := by
  exact impossible113 w (coreNext w physicalCatalog event112 hs rows112 ids112 query112 progress112)

theorem impossible111 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s111) (coreValues (coreColumn ps z))) : False := by
  exact impossible112 w (coreNext w physicalCatalog event111 hs rows111 ids111 query111 progress111)

theorem impossible110 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s110) (coreValues (coreColumn ps z))) : False := by
  exact impossible111 w (coreNext w physicalCatalog event110 hs rows110 ids110 query110 progress110)

theorem impossible109 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s109) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1461702) left109 right109 with hl | hr
  · exact impossible110 w hl
  · exact impossible118 w hr

theorem impossible108 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s108) (coreValues (coreColumn ps z))) : False := by
  exact impossible109 w (coreNext w physicalCatalog event108 hs rows108 ids108 query108 progress108)

theorem impossible107 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s107) (coreValues (coreColumn ps z))) : False := by
  exact impossible108 w (coreNext w physicalCatalog event107 hs rows107 ids107 query107 progress107)

theorem impossible106 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s106) (coreValues (coreColumn ps z))) : False := by
  exact impossible107 w (coreNext w physicalCatalog event106 hs rows106 ids106 query106 progress106)

theorem impossible105 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s105) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event105 hs rows105 5284 query105

theorem impossible104 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s104) (coreValues (coreColumn ps z))) : False := by
  exact impossible105 w (coreNext w physicalCatalog event104 hs rows104 ids104 query104 progress104)

theorem impossible103 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s103) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event103 hs rows103 5240 query103

theorem impossible102 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s102) (coreValues (coreColumn ps z))) : False := by
  exact impossible103 w (coreNext w physicalCatalog event102 hs rows102 ids102 query102 progress102)

theorem impossible101 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s101) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1462821) left101 right101 with hl | hr
  · exact impossible102 w hl
  · exact impossible104 w hr

theorem impossible100 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s100) (coreValues (coreColumn ps z))) : False := by
  exact impossible101 w (coreNext w physicalCatalog event100 hs rows100 ids100 query100 progress100)

theorem impossible99 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s99) (coreValues (coreColumn ps z))) : False := by
  exact impossible100 w (coreNext w physicalCatalog event99 hs rows99 ids99 query99 progress99)

theorem impossible98 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s98) (coreValues (coreColumn ps z))) : False := by
  exact impossible99 w (coreNext w physicalCatalog event98 hs rows98 ids98 query98 progress98)

theorem impossible97 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s97) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event97 hs rows97 5100 query97

theorem impossible96 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s96) (coreValues (coreColumn ps z))) : False := by
  exact impossible97 w (coreNext w physicalCatalog event96 hs rows96 ids96 query96 progress96)

theorem impossible95 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s95) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event95 hs rows95 5057 query95

theorem impossible94 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s94) (coreValues (coreColumn ps z))) : False := by
  exact impossible95 w (coreNext w physicalCatalog event94 hs rows94 ids94 query94 progress94)

theorem impossible93 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s93) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1462821) left93 right93 with hl | hr
  · exact impossible94 w hl
  · exact impossible96 w hr

theorem impossible92 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s92) (coreValues (coreColumn ps z))) : False := by
  exact impossible93 w (coreNext w physicalCatalog event92 hs rows92 ids92 query92 progress92)

theorem impossible91 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s91) (coreValues (coreColumn ps z))) : False := by
  exact impossible92 w (coreNext w physicalCatalog event91 hs rows91 ids91 query91 progress91)

theorem impossible90 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s90) (coreValues (coreColumn ps z))) : False := by
  exact impossible91 w (coreNext w physicalCatalog event90 hs rows90 ids90 query90 progress90)

theorem impossible89 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s89) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (520) left89 right89 with hl | hr
  · exact impossible90 w hl
  · exact impossible98 w hr

theorem impossible88 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s88) (coreValues (coreColumn ps z))) : False := by
  exact impossible89 w (coreNext w physicalCatalog event88 hs rows88 ids88 query88 progress88)

theorem impossible87 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s87) (coreValues (coreColumn ps z))) : False := by
  exact impossible88 w (coreNext w physicalCatalog event87 hs rows87 ids87 query87 progress87)

theorem impossible86 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s86) (coreValues (coreColumn ps z))) : False := by
  exact impossible87 w (coreNext w physicalCatalog event86 hs rows86 ids86 query86 progress86)

theorem impossible85 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s85) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event85 hs rows85 4822 query85

theorem impossible84 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s84) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event84 hs rows84 4821 query84

theorem impossible83 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s83) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1460583) left83 right83 with hl | hr
  · exact impossible84 w hl
  · exact impossible85 w hr

theorem impossible82 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s82) (coreValues (coreColumn ps z))) : False := by
  exact impossible83 w (coreNext w physicalCatalog event82 hs rows82 ids82 query82 progress82)

theorem impossible81 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s81) (coreValues (coreColumn ps z))) : False := by
  exact impossible82 w (coreNext w physicalCatalog event81 hs rows81 ids81 query81 progress81)

theorem impossible80 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s80) (coreValues (coreColumn ps z))) : False := by
  exact impossible81 w (coreNext w physicalCatalog event80 hs rows80 ids80 query80 progress80)

theorem impossible79 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s79) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event79 hs rows79 4723 query79

theorem impossible78 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s78) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event78 hs rows78 4722 query78

theorem impossible77 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s77) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1460583) left77 right77 with hl | hr
  · exact impossible78 w hl
  · exact impossible79 w hr

theorem impossible76 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s76) (coreValues (coreColumn ps z))) : False := by
  exact impossible77 w (coreNext w physicalCatalog event76 hs rows76 ids76 query76 progress76)

theorem impossible75 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s75) (coreValues (coreColumn ps z))) : False := by
  exact impossible76 w (coreNext w physicalCatalog event75 hs rows75 ids75 query75 progress75)

theorem impossible74 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s74) (coreValues (coreColumn ps z))) : False := by
  exact impossible75 w (coreNext w physicalCatalog event74 hs rows74 ids74 query74 progress74)

theorem impossible73 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s73) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (520) left73 right73 with hl | hr
  · exact impossible74 w hl
  · exact impossible80 w hr

theorem impossible72 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s72) (coreValues (coreColumn ps z))) : False := by
  exact impossible73 w (coreNext w physicalCatalog event72 hs rows72 ids72 query72 progress72)

theorem impossible71 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s71) (coreValues (coreColumn ps z))) : False := by
  exact impossible72 w (coreNext w physicalCatalog event71 hs rows71 ids71 query71 progress71)

theorem impossible70 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s70) (coreValues (coreColumn ps z))) : False := by
  exact impossible71 w (coreNext w physicalCatalog event70 hs rows70 ids70 query70 progress70)

theorem impossible69 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s69) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1461702) left69 right69 with hl | hr
  · exact impossible70 w hl
  · exact impossible86 w hr

theorem impossible68 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s68) (coreValues (coreColumn ps z))) : False := by
  exact impossible69 w (coreNext w physicalCatalog event68 hs rows68 ids68 query68 progress68)

theorem impossible67 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s67) (coreValues (coreColumn ps z))) : False := by
  exact impossible68 w (coreNext w physicalCatalog event67 hs rows67 ids67 query67 progress67)

theorem impossible66 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s66) (coreValues (coreColumn ps z))) : False := by
  exact impossible67 w (coreNext w physicalCatalog event66 hs rows66 ids66 query66 progress66)

theorem impossible65 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s65) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (1041) left65 right65 with hl | hr
  · exact impossible66 w hl
  · exact impossible106 w hr

theorem impossible64 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s64) (coreValues (coreColumn ps z))) : False := by
  exact impossible65 w (coreNext w physicalCatalog event64 hs rows64 ids64 query64 progress64)

theorem impossible63 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s63) (coreValues (coreColumn ps z))) : False := by
  exact impossible64 w (coreNext w physicalCatalog event63 hs rows63 ids63 query63 progress63)

theorem impossible62 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s62) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1463940) left62 right62 with hl | hr
  · exact impossible63 w hl
  · exact impossible126 w hr

theorem impossible61 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s61) (coreValues (coreColumn ps z))) : False := by
  exact impossible62 w (coreNext w physicalCatalog event61 hs rows61 ids61 query61 progress61)

theorem impossible60 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s60) (coreValues (coreColumn ps z))) : False := by
  exact impossible61 w (coreNext w physicalCatalog event60 hs rows60 ids60 query60 progress60)

theorem impossible59 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s59) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (2083) left59 right59 with hl | hr
  · exact impossible60 w hl
  · exact impossible181 w hr

theorem impossible58 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s58) (coreValues (coreColumn ps z))) : False := by
  exact impossible59 w (coreNext w physicalCatalog event58 hs rows58 ids58 query58 progress58)

theorem impossible57 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s57) (coreValues (coreColumn ps z))) : False := by
  exact impossible58 w (coreNext w physicalCatalog event57 hs rows57 ids57 query57 progress57)

theorem impossible56 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s56) (coreValues (coreColumn ps z))) : False := by
  exact impossible57 w (coreNext w physicalCatalog event56 hs rows56 ids56 query56 progress56)

theorem impossible55 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s55) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event55 hs rows55 4207 query55

theorem impossible54 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s54) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event54 hs rows54 4206 query54

theorem impossible53 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s53) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (3124) left53 right53 with hl | hr
  · exact impossible54 w hl
  · exact impossible55 w hr

theorem impossible52 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s52) (coreValues (coreColumn ps z))) : False := by
  exact impossible53 w (coreNext w physicalCatalog event52 hs rows52 ids52 query52 progress52)

theorem impossible51 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s51) (coreValues (coreColumn ps z))) : False := by
  exact impossible52 w (coreNext w physicalCatalog event51 hs rows51 ids51 query51 progress51)

theorem impossible50 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s50) (coreValues (coreColumn ps z))) : False := by
  exact impossible51 w (coreNext w physicalCatalog event50 hs rows50 ids50 query50 progress50)

theorem impossible49 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s49) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event49 hs rows49 4107 query49

theorem impossible48 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s48) (coreValues (coreColumn ps z))) : False := by
  exact impossible49 w (coreNext w physicalCatalog event48 hs rows48 ids48 query48 progress48)

theorem impossible47 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s47) (coreValues (coreColumn ps z))) : False := by
  exact impossible48 w (coreNext w physicalCatalog event47 hs rows47 ids47 query47 progress47)

theorem impossible46 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s46) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event46 hs rows46 4034 query46

theorem impossible45 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s45) (coreValues (coreColumn ps z))) : False := by
  exact impossible46 w (coreNext w physicalCatalog event45 hs rows45 ids45 query45 progress45)

theorem impossible44 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s44) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1455481) left44 right44 with hl | hr
  · exact impossible45 w hl
  · exact impossible47 w hr

theorem impossible43 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s43) (coreValues (coreColumn ps z))) : False := by
  exact impossible44 w (coreNext w physicalCatalog event43 hs rows43 ids43 query43 progress43)

theorem impossible42 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s42) (coreValues (coreColumn ps z))) : False := by
  exact impossible43 w (coreNext w physicalCatalog event42 hs rows42 ids42 query42 progress42)

theorem impossible41 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s41) (coreValues (coreColumn ps z))) : False := by
  exact impossible42 w (coreNext w physicalCatalog event41 hs rows41 ids41 query41 progress41)

theorem impossible40 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s40) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (2083) left40 right40 with hl | hr
  · exact impossible41 w hl
  · exact impossible50 w hr

theorem impossible39 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s39) (coreValues (coreColumn ps z))) : False := by
  exact impossible40 w (coreNext w physicalCatalog event39 hs rows39 ids39 query39 progress39)

theorem impossible38 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s38) (coreValues (coreColumn ps z))) : False := by
  exact impossible39 w (coreNext w physicalCatalog event38 hs rows38 ids38 query38 progress38)

theorem impossible37 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s37) (coreValues (coreColumn ps z))) : False := by
  exact impossible38 w (coreNext w physicalCatalog event37 hs rows37 ids37 query37 progress37)

theorem impossible36 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s36) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1459465) left36 right36 with hl | hr
  · exact impossible37 w hl
  · exact impossible56 w hr

theorem impossible35 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s35) (coreValues (coreColumn ps z))) : False := by
  exact impossible36 w (coreNext w physicalCatalog event35 hs rows35 ids35 query35 progress35)

theorem impossible34 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s34) (coreValues (coreColumn ps z))) : False := by
  exact impossible35 w (coreNext w physicalCatalog event34 hs rows34 ids34 query34 progress34)

theorem impossible33 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s33) (coreValues (coreColumn ps z))) : False := by
  exact impossible34 w (coreNext w physicalCatalog event33 hs rows33 ids33 query33 progress33)

theorem impossible32 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s32) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (4166) left32 right32 with hl | hr
  · exact impossible33 w hl
  · exact impossible201 w hr

theorem impossible31 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s31) (coreValues (coreColumn ps z))) : False := by
  exact impossible32 w (coreNext w physicalCatalog event31 hs rows31 ids31 query31 progress31)

theorem impossible30 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s30) (coreValues (coreColumn ps z))) : False := by
  exact impossible31 w (coreNext w physicalCatalog event30 hs rows30 ids30 query30 progress30)

theorem impossible29 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s29) (coreValues (coreColumn ps z))) : False := by
  exact impossible30 w (coreNext w physicalCatalog event29 hs rows29 ids29 query29 progress29)

theorem impossible28 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s28) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (8333) left28 right28 with hl | hr
  · exact impossible29 w hl
  · exact impossible219 w hr

theorem impossible27 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s27) (coreValues (coreColumn ps z))) : False := by
  exact impossible28 w (coreNext w physicalCatalog event27 hs rows27 ids27 query27 progress27)

theorem impossible26 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s26) (coreValues (coreColumn ps z))) : False := by
  exact impossible27 w (coreNext w physicalCatalog event26 hs rows26 ids26 query26 progress26)

theorem impossible25 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s25) (coreValues (coreColumn ps z))) : False := by
  exact impossible26 w (coreNext w physicalCatalog event25 hs rows25 ids25 query25 progress25)

theorem impossible24 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s24) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event24 hs rows24 3503 query24

theorem impossible23 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s23) (coreValues (coreColumn ps z))) : False := by
  exact impossible24 w (coreNext w physicalCatalog event23 hs rows23 ids23 query23 progress23)

theorem impossible22 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s22) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1410946) left22 right22 with hl | hr
  · exact impossible23 w hl
  · exact impossible25 w hr

theorem impossible21 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s21) (coreValues (coreColumn ps z))) : False := by
  exact impossible22 w (coreNext w physicalCatalog event21 hs rows21 ids21 query21 progress21)

theorem impossible20 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s20) (coreValues (coreColumn ps z))) : False := by
  exact impossible21 w (coreNext w physicalCatalog event20 hs rows20 ids20 query20 progress20)

theorem impossible19 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s19) (coreValues (coreColumn ps z))) : False := by
  exact impossible20 w (coreNext w physicalCatalog event19 hs rows19 ids19 query19 progress19)

theorem impossible18 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s18) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1468416) left18 right18 with hl | hr
  · exact impossible19 w hl
  · exact impossible225 w hr

theorem impossible17 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s17) (coreValues (coreColumn ps z))) : False := by
  exact impossible18 w (coreNext w physicalCatalog event17 hs rows17 ids17 query17 progress17)

theorem impossible16 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s16) (coreValues (coreColumn ps z))) : False := by
  exact impossible17 w (coreNext w physicalCatalog event16 hs rows16 ids16 query16 progress16)

theorem impossible15 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s15) (coreValues (coreColumn ps z))) : False := by
  exact impossible16 w (coreNext w physicalCatalog event15 hs rows15 ids15 query15 progress15)

theorem impossible14 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s14) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event14 hs rows14 3291 query14

theorem impossible13 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s13) (coreValues (coreColumn ps z))) : False := by
  exact coreFinish w physicalCatalog event13 hs rows13 3290 query13

theorem impossible12 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s12) (coreValues (coreColumn ps z))) : False := by
  exact impossible13 w (coreNext w physicalCatalog event12 hs rows12 ids12 query12 progress12)

theorem impossible11 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s11) (coreValues (coreColumn ps z))) : False := by
  exact impossible12 w (coreNext w physicalCatalog event11 hs rows11 ids11 query11 progress11)

theorem impossible10 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s10) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 25 (26876) left10 right10 with hl | hr
  · exact impossible11 w hl
  · exact impossible14 w hr

theorem impossible9 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s9) (coreValues (coreColumn ps z))) : False := by
  exact impossible10 w (coreNext w physicalCatalog event9 hs rows9 ids9 query9 progress9)

theorem impossible8 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s8) (coreValues (coreColumn ps z))) : False := by
  exact impossible9 w (coreNext w physicalCatalog event8 hs rows8 ids8 query8 progress8)

theorem impossible7 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s7) (coreValues (coreColumn ps z))) : False := by
  exact impossible8 w (coreNext w physicalCatalog event7 hs rows7 ids7 query7 progress7)

theorem impossible6 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s6) (coreValues (coreColumn ps z))) : False := by
  rcases coreSplit hs 24 (1353476) left6 right6 with hl | hr
  · exact impossible7 w hl
  · exact impossible15 w hr

theorem impossible5 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s5) (coreValues (coreColumn ps z))) : False := by
  exact impossible6 w (coreNext w physicalCatalog event5 hs rows5 ids5 query5 progress5)

theorem impossible4 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s4) (coreValues (coreColumn ps z))) : False := by
  exact impossible5 w (coreNext w physicalCatalog event4 hs rows4 ids4 query4 progress4)

theorem impossible3 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s3) (coreValues (coreColumn ps z))) : False := by
  exact impossible4 w (coreNext w physicalCatalog event3 hs rows3 ids3 query3 progress3)

theorem impossible2 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s2) (coreValues (coreColumn ps z))) : False := by
  exact impossible3 w (coreNext w physicalCatalog event2 hs rows2 ids2 query2 progress2)

theorem impossible1 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s1) (coreValues (coreColumn ps z))) : False := by
  exact impossible2 w (coreNext w physicalCatalog event1 hs rows1 ids1 query1 progress1)

theorem impossible0 {ps z} (w : CoreWitness ps z) (hs : within (coreSnap s0) (coreValues (coreColumn ps z))) : False := by
  exact impossible1 w (coreNext w physicalCatalog event0 hs rows0 ids0 query0 progress0)

theorem no_core_witness {ps z} (w : CoreWitness ps z) : False :=
  impossible0 w (initial_core_state w s0 initial_ok)

end AmbidextrousSofa.Radix.CoreTree
