import ZwsCheckPrimeMarkEdgeRate

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

local notation "τ" => Rougher.tau

def divisorMoment (n k : ℕ) : ℝ := ∑ m ∈ Icc 1 n, τ m ^ k / m

lemma divisor_moment_harmonic (hn : 1 ≤ n) (k : ℕ) :
    divisorMoment n k ≤ envelope n ^ (2^k) := by
  induction k with
  | zero =>
    simp only [divisorMoment,pow_zero,pow_one,one_div]
    exact (Balance.inverse_sum hn le_rfl).trans (env_big n)
  | succ k ih =>
    have h0 : 0 ≤ divisorMoment n k := sum_nonneg fun m _ =>
      div_nonneg (pow_nonneg (tau_nn m) _) (Nat.cast_nonneg _)
    have hs := by_factors n (fun d j => (τ d^k/d)*(τ j^k/j))
      (fun d j => by have := tau_nn d; have := tau_nn j; positivity)
    rw [pow_succ (2:ℕ),pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ h0 ih 2)
    rw [sq,divisorMoment,divisorMoment,sum_mul]
    simp only [mul_sum]
    refine le_trans ?_ hs
    refine sum_le_sum fun m hm => ?_
    have he : (τ m)^(k+1)/m = ∑ _ ∈ m.divisors, (τ m)^k / m := by
      rw [sum_const,nsmul_eq_mul,pow_succ,← mul_div_assoc,show (↑m.divisors.card:ℝ) = τ m from rfl,mul_comm _ (τ m)]
    rw [he]
    refine sum_le_sum fun d hd => ?_
    have hh := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    rw [div_mul_div_comm,← mul_pow,← Nat.cast_mul,hh]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nn _) ?_ _) (Nat.cast_nonneg _)
    simpa only [hh] using tau_mul d (m/d)

theorem divisor_moment (hn : 1 ≤ n) (k : ℕ) :
    ∑ m ∈ Icc 1 n, τ m ^ k ≤ n * envelope n ^ (2^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (divisor_moment_harmonic hn k)
    (Nat.cast_nonneg _))
  rw [divisorMoment,mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < m),mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) (pow_nonneg (tau_nn _) _)

lemma divides_tau (hp : 1 ≤ p) (hd : d ∣ p) : τ d ≤ τ p := by
  unfold Rougher.tau
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro r hr
  exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hr).trans hd,Nat.ne_of_gt hp⟩

lemma tau_pair (p m : ℕ) (k j : ℕ) :
    τ p^k * τ m^j ≤ τ p ^ (k+j) + τ m ^ (k+j) := by
  rw [pow_add,pow_add]
  rcases le_total (τ p) (τ m) with h|h
  · refine le_trans ?_ (le_add_of_nonneg_left (by have := tau_nn p;positivity))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_nn _) h _) (pow_nonneg (tau_nn _) _)
  refine le_trans ?_ (le_add_of_nonneg_right (by have := tau_nn m;positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nn _) h _) (pow_nonneg (tau_nn _) _)

#print axioms divisor_moment_harmonic
#print axioms divisor_moment
#print axioms divides_tau
#print axioms tau_pair

end ZwsAudit.PrimeMark
end
