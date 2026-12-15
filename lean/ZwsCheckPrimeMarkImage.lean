import ZwsCheckPrimeMarkKernel

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma words_size (z X : ℕ) : ((words z X).card:ℝ) ≤ X := by
  have hh := card_le_card (show words z X ⊆ Icc 1 X from filter_subset ..)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact_mod_cast hh

lemma divisors_fit (hq : q ∈ words z X) : q.divisors ⊆ Icc 1 X := by
  intro d hd
  have hv := extent hq hd (by decide : 0 < 1)
  simpa only [one_mul] using hv

lemma net_size (hq : q ∈ words z X) :
    ∑ d ∈ q.divisors, |Tune.weight q d| ≤ (X:ℝ)^2 := by
  have ht := card_le_card (divisors_fit hq)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  calc
    _ ≤ ∑ _d ∈ q.divisors, (X:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [Tune.weight,abs_mul,abs_mul,abs_of_nonneg (Zero.coeff_nonneg _),Nat.abs_cast]
      exact (mul_le_of_le_one_left (by positivity) (Zero.coeff_le q)).trans
        ((mul_le_of_le_one_left (Nat.cast_nonneg d) (Zero.mob_le _)).trans
          (Nat.cast_le.mpr (mem_Icc.mp (divisors_fit hq hd)).2))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (Nat.cast_nonneg _)

lemma fixed_response (hr : 0 < R) (hv : R ∣ p) (hp : beyond X p) (z : ℕ) :
    Pivot.poly (sieveNet z X R) (R*X) p = massAt z X := by
  have hx := net_eval hr z X (fun t => if t ∣ p then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at hx
  refine hx.trans (sum_congr rfl fun q hq => ?_)
  have h1 : 1 ∈ q.divisors := Nat.mem_divisors.mpr
    ⟨one_dvd _,(show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1).ne'⟩
  rw [sum_eq_single_of_mem _ h1]
  · simp [Tune.weight,hv]
  intro d hd hn
  refine ite_eq_right fun h => ?_
  obtain ⟨r,hr1,h2⟩ := Nat.exists_prime_and_dvd hn
  have hy := Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) h2
  exact (hp r hr1 (dvd_trans h2 (dvd_trans (dvd_mul_left d R) h))).not_ge
    (hy.trans (mem_Icc.mp (divisors_fit hq hd)).2)

#print axioms words_size
#print axioms divisors_fit
#print axioms net_size
#print axioms fixed_response

end ZwsAudit.PrimeMark
end
