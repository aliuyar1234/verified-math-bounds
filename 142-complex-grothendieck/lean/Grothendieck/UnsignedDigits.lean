import Grothendieck.FieldTables

namespace Grothendieck.Harmonic

def packN (bits : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,start => f start + (packN bits f n (start+1) <<< bits)

def readN (bits word i : ℕ) : ℕ := (word >>> (bits*i)) % (2^bits)

theorem readN_pack (bits : ℕ) (f : ℕ → ℕ) (hf : ∀ i,f i<2^bits) (n start : ℕ) {j : ℕ} (hj : j<n) :
    readN bits (packN bits f n start) j=f (start+j) := by
  induction n generalizing start j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp only [packN,readN,Nat.mul_zero,Nat.shiftRight_zero,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hf start),Nat.add_zero]
    | succ j =>
      have hr : readN bits (packN bits f n (start+1)) j=f (start+1+j) := ih _ (by omega)
      unfold readN at hr ⊢
      rw [packN,Nat.mul_add,Nat.mul_one,Nat.add_comm (bits*j) bits,Nat.shiftRight_add]
      rw [Nat.shiftRight_eq_div_pow _ bits,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt (hf start),Nat.zero_add,hr]
      congr 1
      omega

def selectBits (k : ℕ) (x : ℤ) := ((x >>> (56*k)) % (2^56) : ℤ)

theorem selectBits_eq (x : ℤ) (k : ℕ) : selectBits k x=getDigit radix bias x k+bias := by
  have hr : radix=(2:ℤ)^56 := by decide
  simp only [selectBits,getDigit,hr,sub_add_cancel,Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

def dictionaryPiece (k block : ℕ) : ℕ :=
  packN 56 (fun j => (selectBits k (fixedDirection j)).toNat) 32 (32*block)

def indicesPiece (shifts : Array ℤ) (j : ℕ) : ℕ := packN 11 (fun i => index edges i (shifts[j]?.getD 0)) 96 0

structure IndexCache (s : Array ℤ) where
  words : Array ℕ
  checked : ∀ j : Fin 96, words[j.val]?.getD 0=indicesPiece s j.val

structure ModeCache (k : ℕ) where
  words : Array ℕ
  checked : ∀ j : Fin 33, words[j.val]?.getD 0=dictionaryPiece k j.val

theorem IndexCache.correct {s : Array ℤ} (c : IndexCache s) (i j : Fin 96) :
    readN 11 (c.words[j.val]?.getD 0) i.val=index edges i.val (s[j.val]?.getD 0) := by
  rw [c.checked,indicesPiece,readN_pack _ _ (fun n => (index_bound edges n _).trans (by decide)) _ _ i.isLt,Nat.zero_add]

def cachedNumber (dict : Array ℕ) (key : ℕ) : ℤ := (readN 56 (dict[key/32]?.getD 0) (key%32):ℤ)-bias

theorem ModeCache.correct {k : ℕ} (d : ModeCache k) (key : ℕ) (hk : key<1025) :
    cachedNumber d.words key=getDigit radix bias (fixedDirection key) k := by
  have hb (j : ℕ) : (selectBits k (fixedDirection j)).toNat<2^56 := by
    have hh := Int.emod_lt_of_pos (fixedDirection j >>> (56*k)) (by decide : (0:ℤ)<2^56)
    change ((fixedDirection j >>> (56*k))%(2:ℤ)^56).toNat<2^56
    omega
  have hblock : key/32<33 := by omega
  rw [cachedNumber,d.checked ⟨_,hblock⟩,dictionaryPiece,readN_pack _ _ hb _ _ (Nat.mod_lt _ (by decide))]
  have hnon : 0≤selectBits k (fixedDirection key) := Int.emod_nonneg _ (by decide : (2:ℤ)^56≠0)
  rw [Nat.div_add_mod,Int.toNat_of_nonneg hnon,selectBits_eq]
  omega

end Grothendieck.Harmonic
