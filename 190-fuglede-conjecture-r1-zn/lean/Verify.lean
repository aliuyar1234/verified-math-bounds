import FugledeCyclic

open FugledeCyclic

#check theoremA
#check theoremA_size_dvd
#check theoremA_common_complement
#check theoremB
#check theoremB_common_complement
#check theoremB_projection
#check theoremC
#check theoremC_tile_to_spectral
#check theoremC_common_complement

#print axioms theoremA
#print axioms theoremA_size_dvd
#print axioms theoremA_common_complement
#print axioms theoremB
#print axioms theoremB_common_complement
#print axioms theoremB_projection
#print axioms theoremC
#print axioms theoremC_tile_to_spectral
#print axioms theoremC_common_complement

#check charPair_std
#check charPair_sum
#check gram_comm
#check isSpectralPair_comm
#print axioms charPair_std
#print axioms charPair_sum
#print axioms gram_comm
#print axioms isSpectralPair_comm

-- Check the expanded projection statement using the ordinary quotient homomorphism.
example {p n s t v : ℕ} (hp : p.Prime) (hv : v ≤ n) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s.Coprime t) (hm : p.Coprime (s*t)) (hlt : 2^padicValNat 2 t < p)
    [NeZero (p^n*s*t)] [NeZero (p^n*s)] {A B : Finset (ZMod (p^n*s*t))}
    (hk : A.card = p^v*s) (h : IsSpectralPair (p^n*s*t) A B) :
    let π := ZMod.castHom (dvd_mul_right (p^n*s) t) (ZMod (p^n*s))
    Set.InjOn π ↑A ∧ Set.InjOn π ↑B ∧ IsSpectralPair (p^n*s) (A.image π) (B.image π) := by
  have hh := theoremB_projection hp hv hs ht hst hm hlt hk h
  have he : red (N := p^n*s*t) (p^n*s) =
      ZMod.castHom (dvd_mul_right (p^n*s) t) (ZMod (p^n*s)) :=
    funext (red_eq (dvd_mul_right (p^n*s) t))
  unfold Projects at hh
  rwa [he] at hh
