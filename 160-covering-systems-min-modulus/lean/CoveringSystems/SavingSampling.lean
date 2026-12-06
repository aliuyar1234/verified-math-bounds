import CoveringSystems.SavingRough

namespace CoveringSystems.SavingLedger
open DivisorModel PrimeStage

theorem charge_delta_sublist (K r j : Nat) (b : PrimeStage) {ds es : List Nat} (sub : ds.Sublist es) :
    chargeDelta K r j b ds≤chargeDelta K r j b es := by
  let f := fun d => localLoad K d b
  have B := linear_sublist f (fun d => load_nonneg K d b) (extend_sublist sub r j)
  have A := linear_sublist f (fun d => load_nonneg K d b) (sub.map (·*r^(j+1)))
  apply Rat.le_trans _ (charge_delta_lower K r j b es _ _ B A)
  let vs := ds.map (·*r^(j+1))
  have eq : linearValue f (extend r ds (j+1))=linearValue f (extend r ds j)+linearValue f vs := by
    change linearValue f (_++_)=_; simp only [linearValue,List.map_append,List.sum_append,vs]
  change Fibre.charge b.δ (linearValue f (extend r ds (j+1)))-Fibre.charge b.δ (linearValue f (extend r ds j))≤_
  have pos : 0≤linearValue f vs := weight_nonneg vs f (fun d => load_nonneg K d b)
  rw [eq,hinge_increment _ _ _ pos]; exact Rat.le_refl

theorem delta_sublist (K r j : Nat) (bs : List PrimeStage) {ds es : List Nat} (sub : ds.Sublist es) :
    delta K r j bs ds≤delta K r j bs es := by
  induction bs generalizing ds es with
  | nil => exact Rat.le_refl
  | cons b bs ih =>
    rw [delta_step,delta_step]
    have M := mass_mono (law_positive b) (fun e => ih (extend_sublist sub b.prime e))
    have S := charge_delta_sublist K r j b sub
    grind only

private theorem delta_skip_one (K r j : Nat) (b : PrimeStage) (bs : List PrimeStage) (ds : List Nat) :
    delta K r j bs ds≤delta K r j (b::bs) ds := by
  rw [delta_step]
  have L := mass_mono (law_positive b) (fun e => delta_sublist K r j bs (sublist_extend ds b.prime e))
  have C := mass_mul_right (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun _ => 1) (delta K r j bs ds)
  simp only [Exponent.law_total,Rat.one_mul] at C
  rw [C] at L
  have localPos : 0≤chargeDelta K r j b ds := by
    apply (Rat.le_iff_sub_nonneg ..).mp
    apply hinge_mono b.delta_lt
    exact linear_sublist _ (fun d => load_nonneg K d b) (List.sublist_append_left ..)
  grind only

theorem delta_subschedule (K r j : Nat) {bs cs : List PrimeStage} (sub : bs.Sublist cs) (ds : List Nat) :
    delta K r j bs ds≤delta K r j cs ds := by
  induction sub generalizing ds with
  | slnil => exact Rat.le_refl
  | cons b _ ih => exact Rat.le_trans (ih ds) (delta_skip_one K r j b _ ds)
  | cons_cons b _ ih =>
    rw [delta_step,delta_step]
    have M := mass_mono (law_positive b) (fun e => ih (extend b.prime ds e)); grind only

theorem delta_concat (K r j : Nat) (pre bs : List PrimeStage) (ds : List Nat) :
    delta K r j (pre++bs) ds=delta K r j pre ds+expectation pre (delta K r j bs) ds := by
  induction pre generalizing ds with
  | nil => change _=(0-0)+delta K r j bs ds; rw [Rat.sub_self,Rat.zero_add]; rfl
  | cons b pre ih =>
    rw [List.cons_append,delta_step,delta_step,expectation_step]
    have F := mass_congr (Exponent.law b.u (Fibre.cap b.δ) b.depth) (fun e => ih (extend b.prime ds e))
    rw [F,mass_add]; grind only

/-- An arithmetic witness may retain any subsequence of source stages. -/
theorem response_sample {K k : Nat} (b : PrimeStage) {sample bs : List PrimeStage} (sub : sample.Sublist bs)
    (ds : List Nat) (depth : k≤b.depth+1) (r : Nat → Rat)
    (bounds : ∀ i,i<k → r i≤delta K b.prime i sample ds) :
    ((List.range k).map (fun i => b.u^(i+1)*r i)).sum≤b.u*(mass (Exponent.positiveLaw b.u b.depth)
      (fun e => scalarCost K bs (extend b.prime ds e))-scalarCost K bs ds) :=
  geometric_response K b bs ds depth r (fun i hi => Rat.le_trans (bounds i hi) (delta_subschedule _ _ _ sub ds))

end CoveringSystems.SavingLedger
