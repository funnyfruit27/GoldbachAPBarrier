import ZwsCheckShellPay

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Shell
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened hiding price
open ZwsAudit.Quarter
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def stock (n p : ℕ) := log n * logWeight p * (∑ r ∈ line n, ticket n r p)
def value (n p : ℕ) := log n * logWeight p * (∑ r ∈ line n, response n r (n-p))
def five (n p : ℕ) := if 5 ≤ (n-p).primeFactorsList.length then -value n p else 0
def extra (n p : ℕ) :=
  if 5 ≤ (n-p).primeFactorsList.length then 0 else max 0 (value n p - stock n p)
def net (n : ℕ) := ∑ p ∈ samples (n/2) (5*n/8), five n p
def bonus (n : ℕ) := ∑ p ∈ samples (n/2) (5*n/8), extra n p

lemma bonus_nn (n : ℕ) : 0 ≤ bonus n := by
  apply sum_nonneg
  intro p _
  unfold extra
  split
  · exact le_rfl
  exact le_max_left _ _

lemma no_stock (hf : 5 ≤ (n-p).primeFactorsList.length) : stock n p = 0 := by
  have h0 : (∑ r ∈ line n, ticket n r p) = 0 := by
    refine sum_eq_zero fun r hr => ite_eq_right fun h => ?_
    obtain ⟨he,he'⟩ := mem_filter.mp (place_info h).2
    have hm := (Gate.pool_info (mem_filter.mp he).1).1
    have h4 := Anchor.least_power hm (show 4 ≤ (n-p).primeFactorsList.length by omega)
    rw [he'] at h4
    have hu : (r:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
      simpa using Anchor.upper_power (by norm_num : 0 < 4) (h4.trans (Nat.sub_le n p))
    exact (Cap.in_factors.mp hr).2.1.not_ge hu
  rw [stock,h0,mul_zero]

lemma account (hl : 0 < log n) (hp : p ∈ samples (n/2) (5*n/8))
    (hm : room n (n-p)) :
    stock n p + extra n p ≤ value n p + five n p + charge n p := by
  by_cases hf : 5 ≤ (n-p).primeFactorsList.length
  · rw [extra,five,ite_eq_left hf,ite_eq_left hf,no_stock hf]
    linarith only [charge_nn n p]
  have h1 := outside_cost hl hp hm (by omega)
  have h2 := together hl hp hm
  rw [sum_add_distrib] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hl.le (show 0 ≤ logWeight p from
    Real.log_natCast_nonneg p))
  have h4 : stock n p ≤ value n p + charge n p := by
    unfold stock value
    linarith only [h1,h3]
  rw [extra,five,ite_eq_right hf,ite_eq_right hf,add_zero,add_max]
  exact max_le (by simpa only [add_zero] using h4) (by linarith only [charge_nn n p])

#print axioms bonus_nn
#print axioms no_stock
#print axioms account

end ZwsAudit.Shell
end
