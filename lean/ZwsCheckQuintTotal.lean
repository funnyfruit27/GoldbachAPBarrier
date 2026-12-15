import ZwsCheckQuintSplit

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def sumAt (n : ℕ) (F : ℕ → ℝ) :=
  ∑ p ∈ samples (n/2) (5*n/8), logWeight p * F (n-p)

def excess (n : ℕ) :=
  model n (n/2) (5*n/8) + sumAt n credit - (sumAt n low + sumAt n high)
    - (limitMass n - ZwsAudit.theta (n/2)^2)/2

lemma middle (hn : 16 ≤ n) (hp : p ∈ samples (n/2) (5*n/8)) : 1 < n-p := by
  have h := (mem_Ioc.mp (mem_filter.mp hp).1).2
  omega

theorem refunds (hn : 16 ≤ n) : 0 ≤ sumAt n low ∧ 0 ≤ sumAt n credit :=
  ⟨sum_nonneg (fun p hp => mul_nonneg (log_nn p) (low_nn (middle hn hp))),
   sum_nonneg (fun p hp => mul_nonneg (log_nn p) (credit_nn (middle hn hp)))⟩

theorem totals (hn : 16 ≤ n) :
    composite n (n/2) (5*n/8) = sumAt n low + sumAt n high - sumAt n credit := by
  rw [composite,sumAt,sumAt,sumAt,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [cut (middle hn hp),mul_sub,mul_add]

theorem excess_eq (hn : 16 ≤ n) : offset n = 2 * excess n := by
  rw [offset,recovery,totals hn,excess,limitMass]
  ring

theorem identity_surplus (hw : Window n (n/2) (5*n/8)) (ev : Even n) :
    n * (centralMass n - ZwsAudit.threshold n) =
      2 * (excess n + correction n (n/2) (5*n/8)) := by
  linarith only [true_difference hw ev,excess_eq hw.large]

theorem obstruction (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      model n (n/2) (5*n/8) + sumAt n credit + ZwsAudit.theta (n/2)^2/2 ≤
        sumAt n low + sumAt n high + (1+ε) * limitMass n/2 := by
  filter_upwards [necessary g he,eventually_ge_atTop 16] with n h hn ev hs
  have h' := h ev hs
  rw [excess_eq hn,excess] at h'
  linarith only [h']

#print axioms refunds
#print axioms totals
#print axioms excess_eq
#print axioms identity_surplus
#print axioms obstruction

end ZwsAudit.Quint
end
