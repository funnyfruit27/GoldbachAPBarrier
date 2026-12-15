import ZwsCheckTwinsMertens

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def num (p : ℕ) := p.primeFactors.card

lemma hit_full (h : both n z p) : hits (later z n) p = p.primeFactors := by
  ext q
  rw [hits,mem_filter,in_later,Nat.mem_primeFactors]
  exact ⟨fun hh => ⟨hh.1.1,hh.2,h.1.ne'⟩,
    fun hh => ⟨⟨hh.1,h.2.2.1 q hh.1 hh.2.1,
      (Nat.le_of_dvd h.1 hh.2.1).trans h.2.1.le⟩,hh.2.1⟩⟩

theorem cost_power (b : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {z n : ℕ}, 4 ≤ z → z ≤ n →
      eulerCost (later z n) b ≤ K * (log n / log z) ^ (b^2) := by
  obtain ⟨C,_,hh⟩ := prime_price
  refine ⟨exp ((b:ℝ)^2 * C),exp_pos _,?_⟩
  intro z n hz hn
  have hz1 := log_pos (show (1:ℝ) < z by exact_mod_cast (by omega : 1 < z))
  have hn1 := log_pos (show (1:ℝ) < n by exact_mod_cast (by omega : 1 < n))
  refine (Real.prod_one_add_le_exp_sum (later z n)
    (f:=fun p : ℕ => (b:ℝ)^2/p) (by intros;positivity)).trans ?_
  simp only [div_eq_mul_inv ((b:ℝ)^2),← mul_sum]
  have ht := mul_le_mul_of_nonneg_left (hh hz hn) (sq_nonneg (b:ℝ))
  rw [mul_add] at ht
  refine (exp_le_exp.mpr ht).trans_eq ?_
  have hw : exp ((b:ℝ)^2 * log (log n / log z)) = (log n / log z) ^ (b^2) := by
    rw [← Nat.cast_pow,exp_nat_mul,exp_log (by positivity)]
  rw [exp_add,hw]

theorem power_rough (b : ℕ) (hb : 1 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n z : ℕ}, 2 ≤ n → Even n → 4 ≤ z → z^12 ≤ n →
      ∀ U : Finset ℕ, (∀ p ∈ U, both n z p) →
      ∑ p ∈ U, (b:ℝ)^num p ≤ K * scale n z * (log n / log z) ^ (b^2) := by
  obtain ⟨K,hK,he⟩ := cost_power b
  refine ⟨b*K,by positivity,?_⟩
  intro n z hn ev hz hy U hg
  have hs := scale_nonneg hn ev z
  have hl : z ≤ n := (Nat.le_self_pow (by decide : (12:ℕ) ≠ 0) z).trans hy
  have hx := weighted hn ev hz hy hg (later_prime z n)
    (by exact_mod_cast hb : (1:ℝ) ≤ b)
  rw [sum_congr rfl (fun p hp => congrArg
    (fun T : Finset ℕ => (b:ℝ)^T.card) (hit_full (hg p hp)))] at hx
  refine hx.trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he hz hl) hs)
    (Nat.cast_nonneg b)).trans_eq (by ring)

#print axioms hit_full
#print axioms cost_power
#print axioms power_rough

end ZwsAudit.Twins
end
