import ZwsCheckRougherVariation

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def divisibleValue (n a b Q d : ℕ) :=
  ∑ p ∈ (arena n a b).filter (fun p => d ∣ n-p), baseValue n Q p

theorem row_eq (h : Ready n Q C T) (hw : Piece n a b) (hd : d ∈ Icc 2 Q) :
    divisibleValue n a b Q d =
      ∑ p ∈ Ioc a b, divides d (n-p) * rest Q p * log (n-p:ℕ) := by
  rw [divisibleValue,arena,filter_filter,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1,h2⟩ := h.both_large hw hp
  rw [rest_formula h.startQ h1]
  by_cases hm : d ∣ n-p
  · have ht := mem_Icc.mp hd
    have hnp : ¬ (n-p).Prime := fun hx => by
      rcases (Nat.dvd_prime hx).mp hm with he|he <;> omega
    simp [divides,hm,hnp,baseValue,ite_mul]
  simp [divides,hm]

theorem all_multiples (h : Ready n Q C T) (hw : Piece n a b) :
    ∑ d ∈ Icc 2 Q, |divisibleValue n a b Q d| ≤ screenFee n Q C := by
  have ht : 0 ≤ testCharge n Q C * (2*log n) :=
    mul_nonneg (test_nn h) (mul_nonneg (by norm_num) (log_nn _))
  calc
    _ ≤ ∑ _ ∈ Icc 2 Q, testCharge n Q C * (2*log n) := by
      refine sum_le_sum fun d hd => ?_
      rw [row_eq h hw hd]
      have hh := mem_Icc.mp hd
      exact descending n b (test_nn h)
        (rest_count h (hw.frame h.big h.high) (by omega : 1 ≤ d) hh.2) b hw.sorted le_rfl
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,screenFee]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ht

theorem divisor_saving (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ Q, permitted n Q → ∀ a b, Piece n a b →
      ∑ d ∈ Icc 2 Q, |divisibleValue n a b Q d| ≤ Tune.loss n Q a b ε := by
  filter_upwards [set_up g he] with n h ev Q hq a b hw
  obtain ⟨_,_,hr,hv⟩ := h ev Q hq
  have ht := zero_le_one.trans (toll_one n)
  exact (all_multiples hr hw).trans ((le_add_of_nonneg_left
    (mul_nonneg ht (hr.cost_nn _ _))).trans ((payment hr a b).trans (hv _ _)))

#print axioms row_eq
#print axioms all_multiples
#print axioms divisor_saving

end ZwsAudit.Rougher
end
