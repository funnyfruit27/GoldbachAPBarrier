import ZwsCheckCenterCompact

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def pairs (n : ℕ) := Sieve.genuine n (n/2) (5*n/8)
def trueMass (n : ℕ) := exactPairs n (n/2) (5*n/8)

lemma to_pairs (n : ℕ) :
    trueMass n = ∑ p ∈ pairs n, Real.log p * Real.log (n-p:ℕ) := by
  rw [trueMass,exactPairs,Balance.response,pairs,Sieve.genuine,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : Nat.Prime (n-p) <;> simp [theta,logWeight,h]

lemma to_primary (n : ℕ) :
    8 * mainTerm n = ∑ p ∈ pairs n, weights n p * coordinate n (n-p)^3 := by
  rw [mainTerm,bill,pairs,Sieve.genuine,sum_filter,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [primary]
  split <;> ring

lemma primary_bound (hn : 2 ≤ n) :
    8 * mainTerm n ≤ trueMass n ∧ trueMass n ≤ (pairs n).card * log n ^ 2 := by
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  rw [to_primary,to_pairs]
  constructor
  · refine sum_le_sum fun p hp => ?_
    obtain ⟨hs,hm⟩ := mem_filter.mp hp
    have hm1 : 1 ≤ n-p := hm.pos
    have hx : coordinate n (n-p) ≤ 1 := (Screened.coordinate_le hl hm1).mpr
      (by rw [Real.rpow_one];exact_mod_cast Nat.sub_le n p)
    have ht := Cube.x_nn n (n-p)
    have he : weights n p * coordinate n (n-p) = log p * log (n-p:ℕ) := by
      rw [weights,logWeight,coordinate];field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left
      (show coordinate n (n-p)^3 ≤ coordinate n (n-p) by rw [pow_succ];exact mul_le_of_le_one_left ht (pow_le_one₀ ht hx))
      (mul_nonneg hl.le (Real.log_natCast_nonneg p))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hs,hm⟩ := mem_filter.mp hp
  have hu := (mem_Ioc.mp (mem_filter.mp hs).1).2
  rw [sq]
  exact mul_le_mul
    (Real.log_le_log (by exact_mod_cast (mem_filter.mp hs).2.pos)
      (Nat.cast_le.mpr (by omega : p ≤ n)))
    (Real.log_le_log (by exact_mod_cast hm.pos) (Nat.cast_le.mpr (Nat.sub_le n p)))
    (Real.log_natCast_nonneg _) hl.le

#print axioms to_pairs
#print axioms to_primary
#print axioms primary_bound

end ZwsAudit.Center
end
