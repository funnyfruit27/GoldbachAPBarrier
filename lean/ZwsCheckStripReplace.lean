import ZwsCheckStripKeep

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem typical (i j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a b, ∀ p ∈ kept n i j a b,
    |profile (standard n) p - plain (standard n) p| ≤ ε*log n := by
  obtain ⟨K,_,h⟩ := uniform_plain i he
  filter_upwards [h,cut_large j 0 K] with n ha hb a b p hp
  rw [pow_zero,mul_one] at hb
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  have ht := both_here h1
  have hu : num p ≤ depthAt i :=
    (le_max_left _ _).trans (mem_filter.mp (mem_filter.mp h1).1).2
  exact ha (by exact_mod_cast hb : K ≤ cut n j) ht.1 ht.2.1.le
    (mem_filter.mp h1).2.1 hu ht.2.2.1 h2

def modelValue (n p : ℕ) := plain (standard n) p * log (n-p:ℕ)

def tally (n i j a b : ℕ) := ∑ p ∈ kept n i j a b, modelValue n p

lemma each_error (h : |profile (standard n) p - plain (standard n) p| ≤ δ*log n) :
    |baseValue n (standard n) p - modelValue n p| ≤ δ * log n ^ 2 := by
  rw [baseValue,modelValue,← sub_mul,abs_mul,abs_of_nonneg (log_nn _),sq,← mul_assoc]
  exact mul_le_mul h (log_order (Nat.sub_le n p)) (log_nn _) ((abs_nonneg _).trans h)

theorem replace_values (hi : 4 ≤ i) (j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b,
      |Twins.total n (kept n i j a b) - tally n i j a b| ≤ ε * capacityAt n := by
  have hr := room_pos i
  have hd := div_pos he hr
  filter_upwards [typical i j hd,eventually_ge_atTop 2,cut_large i 0 4]
    with n h hn hz ev a b
  rw [pow_zero,mul_one] at hz
  have hx := kept_price (j:=j) (a:=a) (b:=b) hi hn ev (by exact_mod_cast hz)
  rw [Twins.total,tally,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun p hp => each_error (h a b p hp)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hx hd.le).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']

#print axioms typical
#print axioms replace_values

end ZwsAudit.Strip
end
