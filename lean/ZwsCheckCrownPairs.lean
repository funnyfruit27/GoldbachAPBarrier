import ZwsCheckCrownSlots

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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

variable {S T : Finset ℕ}

theorem pair_cap (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hy : z^12 ≤ n)
    (hg : ∀ p ∈ U, Twins.both n z p) (hq : Q^4 ≤ n)
    (hS : ∀ q ∈ S, q.Prime) (hT : ∀ q ∈ T, q.Prime) :
    ∑ p ∈ U, present Q p S * present Q p T ≤
      Twins.scale n z * (modulus (S ∪ T):ℝ)⁻¹ := by
  have hs := scale_nonneg hn ev z
  have h0 : 0 ≤ Twins.scale n z * (modulus (S ∪ T):ℝ)⁻¹ := by positivity
  by_cases h1 : modulus S ≤ Q
  · by_cases h2 : modulus T ≤ Q
    · have hup : ∀ q ∈ S ∪ T, q.Prime := by
        intro q hq
        exact (mem_union.mp hq).elim (hS q) (hT q)
      have hu := (union_size hS T).trans (Nat.mul_le_mul h1 h2)
      have h3 : modulus (S ∪ T) ^ 2 ≤ n := by
        rw [← sq] at hu
        exact (Nat.pow_le_pow_left hu 2).trans (by rw [← pow_mul];exact hq)
      have hr := discount hn ev hz hy hg (mod_pos hup) h3
      rw [← div_eq_mul_inv]
      refine le_trans ?_ hr
      have he : (((U.filter fun p => modulus (S ∪ T) ∣ p).card):ℝ) =
          ∑ p ∈ U, if modulus (S ∪ T) ∣ p then (1:ℝ) else 0 := by
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rw [he]
      refine sum_le_sum fun p _ => ?_
      by_cases hd : modulus S ∣ p
      · by_cases ht : modulus T ∣ p
        · have hv := (mod_dvd hup).mpr (fun q hh => (mem_union.mp hh).elim
            ((mod_dvd hS).mp hd q) ((mod_dvd hT).mp ht q))
          simp [present,h1,h2,hd,ht,hv]
        simp [present,ht]
        split <;> norm_num
      simp [present,hd]
      split <;> norm_num
    simp only [present,h2,false_and,ite_false,mul_zero,sum_const_zero]
    exact h0
  simp only [present,h1,false_and,ite_false,zero_mul,sum_const_zero]
  exact h0

#print axioms pair_cap

end ZwsAudit.Crown
end
