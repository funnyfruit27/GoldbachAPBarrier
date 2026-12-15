import ZwsCheckTuneMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def localFourier (n q : ℕ) : ℝ := Zero.coeff q * ∑ d ∈ q.divisors, mob d * Tune.hits n d

lemma hit_mul (n : ℕ) (h : a.Coprime b) :
    mob (a*b) * Tune.hits n (a*b) = mob a * Tune.hits n a * (mob b * Tune.hits n b) := by
  have hd : a*b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun z => ⟨dvd_trans (dvd_mul_right _ _) z,dvd_trans (dvd_mul_left _ _) z⟩,
    fun z => h.mul_dvd_of_dvd_of_dvd z.1 z.2⟩
  simp only [Tune.hits,hd,mob_mul h,Nat.cast_mul]
  split_ifs <;> first | solve | ring | tauto

@[simp] lemma loc_zero (n : ℕ) : localFourier n 0 = 0 := by simp [localFourier]
@[simp] lemma loc_one (n : ℕ) : localFourier n 1 = 1 := by simp [localFourier,Tune.hits]

lemma loc_mul (n : ℕ) (h : a.Coprime b) :
    localFourier n (a*b) = localFourier n a * localFourier n b := by
  rw [localFourier,localFourier,localFourier,coeff_mul h,
    over_divisors (f:=fun d => mob d * Tune.hits n d) (by simp) (by simp [Tune.hits]) (fun hi => hit_mul n hi) h]
  ring

lemma loc_prime (n : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ∑ d ∈ (p^k).divisors, localFourier n d =
      if p ∣ n then 0 else 1 + 1/((p:ℝ)-1) := by
  rw [Nat.divisors_prime_pow hp,sum_map]
  change (∑ j ∈ range (k+1), localFourier n (p^j)) = _
  suffices (∑ j ∈ range (k+1), localFourier n (p^j)) = ∑ j ∈ range 2, localFourier n (p^j) by
    rw [this,sum_range_succ,sum_range_succ,sum_range_zero,zero_add,pow_zero,loc_one,pow_one,
      localFourier,hp.divisors,sum_pair hp.one_lt.ne,mobp hp,mob1,coeffp hp]
    have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    by_cases hx : p ∣ n
    · simp only [Tune.hits,one_dvd,hx,ite_true,Nat.cast_one]
      field_simp
      ring
    simp [Tune.hits,hx]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro j _ hj
  rw [localFourier,coeffpow hp (not_lt.mp (fun z => hj (mem_range.mpr z))),zero_mul]

theorem synthesize (n e : ℕ) :
    ∑ d ∈ e.divisors, localFourier n d = e * localMass n e := by
  induction e using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [localMass]
  | prime_pow p k hp hk =>
    have hc : n.Coprime (p^k) ↔ ¬p ∣ n := by
      rw [Nat.coprime_comm,Nat.coprime_pow_left_iff hk,hp.coprime_iff_not_dvd]
    simp only [loc_prime n hp hk,localMass,hc]
    by_cases hd : p ∣ n
    · simp [hd]
    rw [ite_eq_right hd,ite_eq_left hd,← prime_total hp hk,total_coeff,div_eq_mul_inv]
  | coprime a b _ _ h ha hb =>
    rw [over_divisors (loc_zero n) (loc_one n) (fun hc => loc_mul n hc) h,ha,hb]
    simp only [localMass,Nat.coprime_mul_iff_right,Nat.totient_mul h,Nat.cast_mul,mul_inv]
    split_ifs <;> first | solve | ring | tauto

#print axioms loc_prime
#print axioms synthesize

end ZwsAudit.Rougher
end
