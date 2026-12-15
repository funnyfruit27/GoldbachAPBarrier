import ZwsCheckZeroPackets

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def invMob (d : ℕ) := mob d / (d:ℝ)

theorem invMob_mul (h : a.Coprime b) : invMob (a*b) = invMob a * invMob b := by
  simp only [invMob,mob_mul h,Nat.cast_mul,div_mul_div_comm]

theorem prime_mask (hp : p.Prime) (hk : 0 < k) :
    ∑ d ∈ (p^k).divisors, invMob d = 1 - 1/(p:ℝ) := by
  rw [Nat.divisors_prime_pow hp,sum_map]
  change (∑ j ∈ range (k+1), invMob (p^j)) = _
  suffices (∑ j ∈ range (k+1), invMob (p^j)) = ∑ j ∈ range 2, invMob (p^j) by
    rw [this]
    simp [sum_range_succ,invMob,mobp hp,sub_eq_add_neg,neg_div]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro j _ hj
  simp [invMob,mobpow hp (not_lt.mp (fun z => hj (mem_range.mpr z)) : 2 ≤ j)]

theorem totient_mask (n : ℕ) :
    ∑ d ∈ n.divisors, invMob d = (n.totient:ℝ)/n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [invMob]
  | prime_pow p k hp hk =>
    rw [prime_mask hp hk,Nat.totient_prime_pow hp hk,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,
      Nat.cast_one,Nat.cast_pow,Nat.cast_pow]
    have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have ht : (p:ℝ)^k = (p:ℝ)^(k-1)*p := by rw [← pow_succ,Nat.sub_add_cancel hk]
    rw [ht]
    field_simp
  | coprime a b _ _ h ha hb =>
    have h0 : invMob 0 = 0 := by simp [invMob]
    have h1 : invMob 1 = 1 := by simp [invMob]
    rw [over_divisors h0 h1 invMob_mul h,ha,hb,Nat.totient_mul h,Nat.cast_mul,
      Nat.cast_mul,div_mul_div_comm]

theorem sieve_mask (hn : 1 ≤ n) (p : ℕ) :
    (∑ k ∈ n.divisors, if k ∣ p then mob k else 0) =
      if p.Coprime n then (1:ℝ) else 0 := by
  have hne := Nat.gcd_pos_of_pos_right p hn
  have he : (n.divisors.filter fun k => k ∣ p) = (p.gcd n).divisors := by
    ext k
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,Nat.ne_of_gt hne⟩,fun h => ⟨⟨h.1.2,by omega⟩,h.1.1⟩⟩
  rw [← sum_filter,he]
  have hx := congrArg (fun f : ArithmeticFunction ℝ => f (p.gcd n))
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R:=ℝ))
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply,Nat.Coprime,mob] using hx

theorem sample_good (hw : Window n a b) (hp : p ∈ samples a b) : p.Coprime n := by
  obtain ⟨h,hp⟩ := mem_filter.mp hp
  have ha := mem_Ioc.mp h
  have h1 := hw.lower
  have h2 := hw.upper
  have h3 := hw.large
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h4 := Nat.le_of_dvd (by omega : 0 < n-p) (Nat.dvd_sub hd (dvd_refl p))
  omega

theorem complement_good (h : p.Coprime n) (hp : p ≤ n) : (n-p).Coprime n := by
  have hz := (Nat.coprime_sub_self_left hp).mpr h.symm
  have hh := Nat.coprime_self_add_right.mpr hz
  rwa [Nat.sub_add_cancel hp] at hh

#print axioms totient_mask
#print axioms sieve_mask
#print axioms sample_good
#print axioms complement_good

end ZwsAudit.Zero
end
