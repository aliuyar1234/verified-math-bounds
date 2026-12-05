import Grothendieck.BinEnclosures

namespace Grothendieck.Harmonic.Leading

def grid : ℕ := 2^55
private def precision : Array ℕ := #[4, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 19, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 31, 31, 32, 33, 34, 34, 35, 36, 37, 39, 40, 41, 43, 45, 47, 50, 53, 58, 66, 134]
def ticks0 : Array ℤ := #[12401730616594, 37179584395137, 61880703914564, 86454226260546, 110849726924005, 135017392207870, 158908188700466, 182474029008545, 205667932966095, 228444183562801, 250758476868458, 272568065266290, 293831893348839, 314510725874587, 334567267231298, 373120497057308, 373639570635014, 391587677311394, 430761037846389, 448907741810583, 442418281467175, 481577627601950, 496891989990023, 485319854318424, 523858584603625, 536174827013105, 575102218945915, 558169243689286, 567302364757234, 604351877430649, 582757641755548, 618287783867584, 623668450106082, 597901135672067, 660914690900571, 632867575824445, 633695097165797, 663588845018017, 632072945080140, 659640431259471, 655953212514476, 680668254886676, 645137908249841, 667192519483438, 658734951021367, 649300145530692, 638954195417155, 654792195710494, 641728130209284, 627864240074253, 613280972921507, 622638401031681, 605489504737956, 587800124222868, 592063041885020, 572034429436039, 572505049332316, 550331583026351, 528021692361880, 523973770479713, 500003210552001, 492764600663945, 467510441458296, 457462483657612, 431364990084260, 432045102653228, 391678426961448, 388846559709641, 360935795159204, 353600422223191, 324944685656679, 305897670775332, 286171841052385, 265999580840250, 251565913087088, 229888325980798, 208572676034451, 195980114030178, 173853781034723, 155965410975717, 138076974702190, 122686187937991, 106890804494672, 92636063679548, 77072825730562, 64373880052038, 52527634813139, 41499080763509, 31444742686236, 22984517991448, 15972266969280, 10013442042251, 5641256578298, 2537757014000, 758838186196, 72271925280]
def ticks1 : Array ℤ := #[153401542555, 1073050607732, 2908551990803, 5652331785422, 9293077976892, 13815798704870, 19201899364745, 25429278054439, 32472438757216, 40302621539670, 48887948938093, 58193587606891, 68181924210129, 78812754452517, 90043484069706, 107525107985625, 114783831833037, 127560860570230, 148525055075134, 163546933867439, 169602658220693, 193785480443490, 209650423741935, 214005545807371, 240975372769871, 257110843546827, 287290514400209, 290002082574213, 305825443689067, 337896478204265, 337486395732887, 370439458228742, 386451189267566, 382451927387376, 436311909705549, 431081580490373, 444639087960888, 479545057426597, 470039369586114, 504387406431670, 515658770654265, 550040902903114, 535503564800437, 568467030264498, 576054666767912, 582385941100301, 587455774070503, 617040226182580, 619767737565090, 621091795518777, 621037630617035, 645405819039217, 642410178252928, 637990704563840, 657356138662650, 649640890334170, 664985441789338, 653738559738822, 641156928786149, 650307239817380, 634226941036094, 638753503892854, 619255178340515, 619118227803032, 596433891822161, 610442384715334, 565458325161949, 573510193704768, 543973832820609, 544647419416565, 511613157347802, 492222249118193, 470674781357860, 447231211361362, 432533191946669, 404346752526053, 375301109210084, 360952211595935, 327918412257427, 301325882508667, 273362385733260, 249048737638837, 222660603476531, 198198097426007, 169517070083583, 145687656562097, 122501953325455, 99903937911946, 78291095224518, 59327087108288, 42887235186368, 28095714566845, 16643174397747, 7950673604638, 2566216477610, 271407232367]

def tick (i : Fin 96) (m : Bool) : ℤ := (if m then ticks1 else ticks0)[i.val]?.getD 0

def binValue (i : Fin 96) (m : Bool) : Enclosure := ⟨(tick i m:ℚ)/grid,1/(grid:ℚ)⟩

private def check (i : Fin 96) (m : Bool) : Prop :=
  let n := precision[i.val]?.getD 0
  let a := edge i.castSucc
  let b := edge i.succ
  let d := if m then 2 else 1
  let c := 2*Radial.center a b d n
  let e := 2*Radial.radius a b d n
  2*b^2 ≤ n+1 ∧ |c-(binValue i m).center|+e ≤ (binValue i m).error

private instance (i : Fin 96) (m : Bool) : Decidable (check i m) := by unfold check; infer_instance

set_option maxHeartbeats 0 in
private theorem block0 : ∀ j : Fin 8, ∀ m : Bool, check ⟨0+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block1 : ∀ j : Fin 8, ∀ m : Bool, check ⟨8+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block2 : ∀ j : Fin 8, ∀ m : Bool, check ⟨16+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block3 : ∀ j : Fin 8, ∀ m : Bool, check ⟨24+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block4 : ∀ j : Fin 8, ∀ m : Bool, check ⟨32+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block5 : ∀ j : Fin 8, ∀ m : Bool, check ⟨40+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block6 : ∀ j : Fin 8, ∀ m : Bool, check ⟨48+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block7 : ∀ j : Fin 8, ∀ m : Bool, check ⟨56+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block8 : ∀ j : Fin 8, ∀ m : Bool, check ⟨64+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block9 : ∀ j : Fin 8, ∀ m : Bool, check ⟨72+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block10 : ∀ j : Fin 8, ∀ m : Bool, check ⟨80+j.val,by omega⟩ m := by decide +kernel
set_option maxHeartbeats 0 in
private theorem block11 : ∀ j : Fin 8, ∀ m : Bool, check ⟨88+j.val,by omega⟩ m := by decide +kernel

private theorem checked (i : Fin 96) (m : Bool) : check i m := by
  let j : Fin 8 := ⟨i.val%8,Nat.mod_lt _ (by decide)⟩
  by_cases h0 : i.val/8=0
  · convert! block0 j m using 1
    apply Fin.ext; dsimp [j]; omega
  by_cases h1 : i.val/8=1
  · convert! block1 j m using 1
    apply Fin.ext; dsimp [j]; omega
  by_cases h2 : i.val/8=2
  · convert! block2 j m using 1
    apply Fin.ext; dsimp [j]; omega
  by_cases h3 : i.val/8=3
  · convert! block3 j m using 1
    apply Fin.ext; dsimp [j]; omega
  by_cases h4 : i.val/8=4
  · convert! block4 j m using 1
    apply Fin.ext; dsimp [j]; omega
  by_cases h5 : i.val/8=5
  · convert! block5 j m using 1
    apply Fin.ext; dsimp [j]; omega
  by_cases h6 : i.val/8=6
  · convert! block6 j m using 1
    apply Fin.ext; dsimp [j]; omega
  by_cases h7 : i.val/8=7
  · convert! block7 j m using 1
    apply Fin.ext; dsimp [j]; omega
  by_cases h8 : i.val/8=8
  · convert! block8 j m using 1
    apply Fin.ext; dsimp [j]; omega
  by_cases h9 : i.val/8=9
  · convert! block9 j m using 1
    apply Fin.ext; dsimp [j]; omega
  by_cases h10 : i.val/8=10
  · convert! block10 j m using 1
    apply Fin.ext; dsimp [j]; omega
  convert! block11 j m using 1
  apply Fin.ext; dsimp [j]; omega

theorem binValue_contains (i : Fin 96) (m : Bool) :
    (binValue i m).Contains (2*Radial.moment (edge i.castSucc) (edge i.succ) (if m then 2 else 1)) := by
  obtain ⟨h,h'⟩ := checked i m
  have he := Radial.moment_enclosure (edge_nonneg _) (edge_increasing i) (if m then 2 else 1) _ h
  have hcast := (Rat.cast_le (K:=ℝ)).2 h'
  push_cast at hcast
  let v := Radial.moment (edge i.castSucc) (edge i.succ) (if m then 2 else 1)
  let c := Radial.center (edge i.castSucc) (edge i.succ) (if m then 2 else 1) (precision[i.val]?.getD 0)
  have he' : |v-(c:ℝ)| ≤ _ := he
  change |2*v-((binValue i m).center:ℝ)| ≤ _
  rw [show 2*v-((binValue i m).center:ℝ)=2*(v-(c:ℝ))+(2*(c:ℝ)-(binValue i m).center) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  dsimp only [c] at *
  linarith

end Grothendieck.Harmonic.Leading
