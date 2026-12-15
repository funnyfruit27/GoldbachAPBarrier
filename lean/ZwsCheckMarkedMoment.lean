import ZwsCheckMarkedFee

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma tau_harmonic (hn : 1 ≤ n) (k : ℕ) :
    ∑ m ∈ Icc 1 n, (tau m)^k / m ≤ envelope n ^ (2^k) := by
  induction k with
  | zero =>
    simp only [pow_zero,pow_one,one_div]
    exact (Balance.inverse_sum hn le_rfl).trans (env_big n)
  | succ k ih =>
    have hm (d : ℕ) : 0 ≤ tau d ^ k / d := by have := tau_nn d; positivity
    have hu := by_factors n (fun e j => tau e ^ k / e * (tau j ^ k / j))
      (fun i j => mul_nonneg (hm _) (hm _))
    rw [pow_succ,pow_mul,sq]
    refine le_trans ?_ (mul_self_le_mul_self (sum_nonneg (fun _ _ => hm _)) ih)
    rw [sum_mul]
    simp only [mul_sum]
    refine le_trans ?_ hu
    refine sum_le_sum fun m hx => ?_
    rw [pow_succ',mul_div_assoc,tau,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun e he => ?_
    have hd := Nat.dvd_of_mem_divisors he
    have hh : tau m ≤ tau e * tau (m/e) := by
      simpa only [Nat.mul_div_cancel' hd] using tau_mul e (m/e)
    change tau m ^ k / m ≤ _
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nn m) hh k)
      (Nat.cast_nonneg m)).trans_eq (by
        rw [mul_pow,div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' hd])

theorem moment_bound (hn : 1 ≤ n) (hs : U ⊆ Ioo 0 n) (k : ℕ) :
    ∑ p ∈ U, tau p ^ k ≤ n * envelope n ^ (2^k) := by
  have hv : U ⊆ Icc 1 n := by
    intro p hp
    exact mem_Icc.mpr ⟨(mem_Ioo.mp (hs hp)).1,(mem_Ioo.mp (hs hp)).2.le⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_harmonic hn k) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hv
    (fun i _ _ => by have := tau_nn i; positivity))
  refine sum_le_sum fun p hp => ?_
  have ht := mem_Icc.mp (hv hp)
  have hv' := tau_nn p
  have h0 : (0:ℝ) < p := by exact_mod_cast ht.1
  exact le_trans (by rw [mul_div_cancel₀ _ h0.ne']) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ht.2) (by positivity : 0 ≤ tau p ^ k / p))

lemma div_sum (hn : 1 ≤ n) (hu : D ≤ n) :
    ∑ d ∈ Icc 1 D, tau d ≤ D * envelope n ^ 2 := by
  have hh : Icc 1 D ⊆ Icc 1 n := Icc_subset_Icc_right hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_harmonic hn) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hh
    (fun i _ _ => by have := tau_nn i; positivity))
  refine sum_le_sum fun p hp => ?_
  have ht := mem_Icc.mp hp
  have hv := tau_nn p
  have h0 : (0:ℝ) < p := by exact_mod_cast ht.1
  exact le_trans (by rw [mul_div_cancel₀ _ h0.ne']) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ht.2) (by positivity : 0 ≤ tau p / p))

#print axioms tau_harmonic
#print axioms moment_bound
#print axioms div_sum

end ZwsAudit.Marked
end
