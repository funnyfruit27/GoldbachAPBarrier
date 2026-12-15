import ZwsCheckCrownUnion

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

theorem prime_cube :
    ∃ K : ℝ, 0 < K ∧ ∀ {z n : ℕ}, 4 ≤ z → z ≤ n →
      reciprocalMass (later z n) ≤ K * (log n / log z) ^ 3 := by
  obtain ⟨C,_,hh⟩ := prime_price
  refine ⟨exp (3*C),exp_pos _,?_⟩
  intro z n hz hn
  have hz1 := log_pos (show (1:ℝ) < z by exact_mod_cast (by omega : 1 < z))
  have hn1 := log_pos (show (1:ℝ) < n by exact_mod_cast (by omega : 1 < n))
  rw [price_union]
  refine (Real.prod_one_add_le_exp_sum (later z n)
    (f:=fun p : ℕ => 3/(p:ℝ)) (by intros;positivity)).trans ?_
  simp only [div_eq_mul_inv (3:ℝ),← mul_sum]
  have ht := mul_le_mul_of_nonneg_left (hh hz hn) (by norm_num : 0 ≤ (3:ℝ))
  rw [mul_add] at ht
  refine (exp_le_exp.mpr ht).trans_eq ?_
  have hw : exp ((3:ℝ) * log (log n / log z)) = (log n / log z) ^ 3 := by
    simpa only [Nat.cast_ofNat, exp_log (by positivity : 0 < log n / log z)] using
      exp_nat_mul (log (log n / log z)) 3
  rw [exp_add,hw]

lemma union_size {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (T : Finset ℕ) :
    modulus (S ∪ T) ≤ modulus S * modulus T := by
  have he : modulus (S ∪ T) * modulus (S ∩ T) = modulus S * modulus T :=
    prod_union_inter
  rw [← he]
  exact Nat.le_mul_of_pos_right _ (mod_pos fun q hq => hS q (mem_inter.mp hq).1)

#print axioms prime_cube
#print axioms union_size

end ZwsAudit.Crown
end
