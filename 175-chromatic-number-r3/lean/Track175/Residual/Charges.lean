module

public import Track175.Residual.ColumnBound
public import Track175.Residual.Envelope

@[expose] public section

namespace Track175.Words
set_option maxHeartbeats 1200000

def boundedColumn (m z : ℤ) := decide (0 ≤ m ∧ m ≤ 2^50) &&
  fits (prefixWord z) (2^161-1) && magPass z

def allowance (m z : ℤ) : ℤ := magnitude z + (m * 2^54) * unitWord N

def lead (r s : ℕ) (qs : List Link) (z : ℤ) : Prefix :=
  ⟨endpoints r s 0 qs, endpoints r s 1 qs, prefixWord z⟩

noncomputable section

/-- One-sided bounds valid at every packed position. The integer e bounds
both the coefficient size and the possible carry from lower positions. -/
def Majorizes (l : ℕ) (z e : ℤ) (x : ℝ) :=
  ∃ v : ℤ, Slot l z v e ∧ |v| ≤ e ∧ x ≤ v

theorem Majorizes.zero (l : ℕ) : Majorizes l 0 0 0 :=
  ⟨0, Slot.zero _, by simp⟩

theorem Majorizes.add {l : ℕ} {a b e f : ℤ} {x y : ℝ} (ha : Majorizes l a e x)
    (hb : Majorizes l b f y) : Majorizes l (a+b) (e+f) (x+y) := by
  obtain ⟨v,hv,he,hx⟩ := ha
  obtain ⟨w,hw,hf,hy⟩ := hb
  refine ⟨v+w, hv.add hw, (abs_add_le _ _).trans (add_le_add he hf), ?_⟩
  rw [Int.cast_add]
  exact add_le_add hx hy

theorem Majorizes.mul {l : ℕ} {a e : ℤ} {x : ℝ} (ha : Majorizes l a e x)
    {w : ℤ} (hw : 0 ≤ w) : Majorizes l (w*a) (w*e) (w*x) := by
  obtain ⟨v,hv,he,hx⟩ := ha
  have hh := hv.mul w
  rw [abs_of_nonneg hw] at hh
  refine ⟨w*v, hh, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left he hw
  · rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_left hx (by exact_mod_cast hw)

theorem Majorizes.budget {l : ℕ} {z limit e : ℤ} {x : ℝ} (hz : Majorizes l z e x)
    (hi : l < N) (hn : 1200 ≤ l) (he : e ≤ 2^185) (hl : |limit| ≤ 2^180)
    (h : budgetPass z limit) : x ≤ limit := by
  obtain ⟨v,hs,hv,hx⟩ := hz
  exact hx.trans (by exact_mod_cast budget_sound hi hn hs (he.trans (by decide)) (hv.trans he) hl h)

theorem Approx.allow {l : ℕ} {z m : ℤ} {x : ℝ} (ha : Approx l z m x)
    (hi : l < N) (hc : boundedColumn m z) :
    Majorizes l (allowance m z) (2^163) |x| := by
  obtain ⟨v,hs,hv,hx⟩ := ha.cert
  simp only [boundedColumn,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hm,hm'⟩,_⟩,hp⟩ := hc
  have hm0 : fits (magnitude z) (2^161-1) := by
    simp only [magPass,Bool.and_eq_true] at hp
    exact hp.1.1
  have hd := fits_bound hm0 (by decide) hi
  have ht := fits_slot hm0 (by decide) hi
  have hu := mag_sound hi hs (by omega) (by omega) hp
  refine ⟨(digit (magnitude z) l:ℤ)+m*2^54, ?_, ?_, ?_⟩
  · have hh := ht.add ((ones_slot hi).mul (m*2^54))
    rw [mul_one,abs_of_nonneg (by positivity : 0 ≤ m * 2^54)] at hh
    exact hh.weaken (by omega)
  · rw [abs_le]; omega
  · have hw : |(v:ℝ)| ≤ digit (magnitude z) l := by exact_mod_cast hu
    have hh := abs_sub (v:ℝ) ((v:ℝ)-x)
    rw [sub_sub_cancel] at hh
    push_cast
    linarith

theorem approx_read {l : ℕ} {z m : ℤ} {x : ℝ} (ha : Approx l z m x)
    (hi : l < 1200) (hc : boundedColumn m z) :
    |((↑((prefixWord z >>> (192*l)) % B) - 2^160:ℤ):ℝ)-x| ≤ (m:ℝ)*2^54 := by
  obtain ⟨v,hs,hv,hx⟩ := ha.cert
  simp only [boundedColumn,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨_,hm⟩,hp⟩,_⟩ := hc
  rwa [read_prefix hi hs (by omega) (by omega) hp]

theorem endpoints_mod (r s l : ℕ) (qs : List Link) :
    endpoints r s l qs = if l%2 = 0 then endpoints r s 0 qs else endpoints r s 1 qs := by
  induction qs with
  | nil => simp [endpoints]
  | cons q qs ih =>
    rw [endpoints, ih]
    split <;> rename_i hh <;> simp [endpoints,endpointTerm,hh]

theorem lead_error {r s l : ℕ} {qs : List Link} {z : ℤ} (h : Certified r s qs z)
    (hi : l < 1200) (hc : boundedColumn (cost r s qs) z) :
    |(S:ℝ)*angular r s l qs - ((lead r s qs z).read l:ℝ)| ≤ (cost r s qs:ℝ)*2^54 := by
  have he := approx_read (h.low (hi.trans (by decide : 1200 < N))) hi hc
  simp only [Prefix.read, lead, ← endpoints_mod, Int.cast_add, Int.cast_mul]
  rw [abs_sub_comm, show ∀ a b c : ℝ, a+b-c = a-(c-b) from fun a b c => by ring]
  exact he

theorem lead_exact {r s l : ℕ} {qs : List Link} {z : ℤ} :
    (S:ℝ)*angular r s l qs - ((lead r s qs z).base l:ℝ) = interior r s l qs := by
  simp only [Prefix.base, lead, ← endpoints_mod, Int.cast_mul, interior]

end
end Track175.Words
