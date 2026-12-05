import MinimumOverlap.Dual.Block8
import MinimumOverlap.Dual.Price

namespace MinimumOverlap.Certificate.Dual.R2

theorem good64 : goodPrice (MinimumOverlap.Certificate.R2.central[64]'(by decide)) :=
  goodPrice_of_check _ 107722538099507943033252416093012771232832629296332800 0 (-7928378804123784607247377824445739962736481516210094080) moves64 bounds64 (by decide +kernel)

theorem good65 : goodPrice (MinimumOverlap.Certificate.R2.central[65]'(by decide)) :=
  goodPrice_of_check _ 108969955673979446656655487655764206843553794280652800 0 (-8194540666683254388580492671713468354635245329905090560) moves65 bounds65 (by decide +kernel)

theorem good66 : goodPrice (MinimumOverlap.Certificate.R2.central[66]'(by decide)) :=
  goodPrice_of_check _ 110109610557199309275401351632394330407369323420057600 0 (-8456418090792906952350823805367884575285964038660423680) moves66 bounds66 (by decide +kernel)

theorem good67 : goodPrice (MinimumOverlap.Certificate.R2.central[67]'(by decide)) :=
  goodPrice_of_check _ 112077126420784660881309456810334189130967704980684800 0 (-8786846711389517413094661413930200427867868070485688320) moves67 bounds67 (by decide +kernel)

theorem good68 : goodPrice (MinimumOverlap.Certificate.R2.central[68]'(by decide)) :=
  goodPrice_of_check _ 116425948788314565562459854291371680499681275674624000 0 (-11176891083678198293996146011971681327969402464763904000) moves68 bounds68 (by decide +kernel)

theorem good69 : goodPrice (MinimumOverlap.Certificate.R2.central[69]'(by decide)) :=
  goodPrice_of_check _ 227730128416531533489586222790333731354394991211315200 0 (-43724184655974054430000554775744076420043838312572518400) moves69 bounds69 (by decide +kernel)

end MinimumOverlap.Certificate.Dual.R2
