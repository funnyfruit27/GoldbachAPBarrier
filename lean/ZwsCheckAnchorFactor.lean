import ZwsCheckGatePool

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Anchor
set_option exponentiation.threshold 12000
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma partition (hm : 1 < m) :
    m.primeFactorsList = m.minFac :: (m/m.minFac).primeFactorsList := by
  obtain ⟨k,h⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
  rw [h,Nat.primeFactorsList]

lemma least_mem (hm : 1 < m) : m.minFac ∈ m.primeFactorsList := by
  rw [partition hm]
  exact List.mem_cons_self

lemma least_power (hm : 1 < m) (hk : k ≤ m.primeFactorsList.length) : m.minFac^k ≤ m := by
  have hi := Nat.pow_le_pow_right (Nat.minFac_pos m) hk
  have hh := List.pow_length_le_prod m.primeFactorsList m.minFac (fun p hp => by
    obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList (by omega : m ≠ 0)).mp hp
    exact Nat.minFac_le_of_dvd hpr.two_le hd)
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at hh
  exact hi.trans hh

lemma prime_rest (hm : 1 < m) (hl : m.primeFactorsList.length = 2) :
    ∃ s, s.Prime ∧ m = m.minFac*s := by
  rw [partition hm,List.length_cons] at hl
  obtain ⟨s,hs⟩ := List.length_eq_one_iff.mp (by omega :
    (m/m.minFac).primeFactorsList.length = 1)
  have hsp := Nat.prime_of_mem_primeFactorsList (show s ∈ (m/m.minFac).primeFactorsList by simp [hs])
  have he := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  rw [partition hm,hs,List.prod_cons,List.prod_singleton] at he
  exact ⟨s,hsp,he.symm⟩

lemma coprime_anchor (hm : 1 < m) (hi : 2*m < n)
    (hp : (n-m).Prime) : n.Coprime m.minFac := by
  have hr := Nat.minFac_prime (by omega : m ≠ 1)
  rw [Nat.coprime_comm,hr.coprime_iff_not_dvd]
  intro hd
  have h := Nat.dvd_sub hd (Nat.minFac_dvd m)
  have hs := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
  have hu := Nat.minFac_le (by omega : 0 < m)
  omega

lemma strict_anchor (hc : n.Coprime r) (hp : r.Prime) (hf : (n:ℝ)^(1/6:ℝ) ≤ r) :
    (n:ℝ)^(1/6:ℝ) < r := by
  apply lt_of_le_of_ne hf
  intro h
  have hi := congrArg (fun y : ℝ => y^6) h
  rw [← Real.rpow_mul_natCast (by positivity),show (1/6:ℝ)*(6:ℕ)=1 by norm_num,
    Real.rpow_one] at hi
  have he : n = r^6 := by exact_mod_cast hi
  exact hp.coprime_iff_not_dvd.mp hc.symm (he ▸ dvd_pow_self r (by decide : 6 ≠ 0))

lemma upper_power (hk : 0 < k) (h : r^k ≤ n) : (r:ℝ) ≤ (n:ℝ)^(1/(k:ℝ)) := by
  have hpow : ((r : ℝ) ^ k) ^ (1 / (k:ℝ)) = r := by
    rw [← Real.rpow_natCast_mul (by positivity),mul_one_div_cancel (by positivity),Real.rpow_one]
  rw [← hpow]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)

#print axioms partition
#print axioms least_power
#print axioms prime_rest
#print axioms coprime_anchor
#print axioms strict_anchor
#print axioms upper_power

end ZwsAudit.Anchor
end
