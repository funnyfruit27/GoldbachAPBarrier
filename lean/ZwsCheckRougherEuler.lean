import ZwsCheckRougherMask

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile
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

def atomPrice (α : ℝ) (d : ℕ) := (d:ℝ)^α * (tau d / d)

lemma atom_nn (α : ℝ) (d : ℕ) : 0 ≤ atomPrice α d := by
  have := tau_nn d
  unfold atomPrice;positivity

lemma atom_mul (α : ℝ) (hh : a.Coprime b) :
    atomPrice α (a*b) = atomPrice α a * atomPrice α b := by
  unfold atomPrice tau
  rw [hh.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
    ← div_mul_div_comm]
  ring

lemma atom_prime (α : ℝ) (hp : Nat.Prime p) :
    ∑ d ∈ p.divisors, atomPrice α d = 1 + (p:ℝ)^α * (2/p) := by
  rw [hp.divisors,sum_pair hp.one_lt.ne]
  simp [atomPrice,tau,hp.divisors,hp.one_lt.ne]

lemma atom_product (α : ℝ) (hs : ∀ p ∈ U, Nat.Prime p) :
    ∑ d ∈ (modulus U).divisors, atomPrice α d =
      ∏ p ∈ U, (1 + (p:ℝ)^α * (2/p)) := by
  induction U using Finset.induction_on with
  | empty => simp [modulus,atomPrice,tau]
  | @insert p V hp ih =>
    have hs' : ∀ q ∈ V, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hp' := hs p (mem_insert_self ..)
    have hc : p.Coprime (modulus V) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp' (hs' q hq)).mpr (fun e => hp (e.symm ▸ hq))
    have hm : modulus (insert p V) = p * modulus V := prod_insert hp
    rw [prod_insert hp,hm,over_divisors (f:=atomPrice α) (by simp [atomPrice])
      (by simp [atomPrice,tau]) (fun h => atom_mul α h) hc,ih hs',atom_prime α hp']

theorem rankin (hM : 1 ≤ M) (ha : 0 ≤ α) (Q n : ℕ) :
    (Q:ℝ)^α * price n (dropped M Q) ≤ ∑ d ∈ M.divisors, atomPrice α d := by
  rw [price,mul_sum]
  have hs : (Icc 1 n).filter (fun d => Q < d ∧ d ∣ M) ⊆ M.divisors :=
    fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2.2,by omega⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => atom_nn α d))
  rw [sum_filter]
  refine sum_le_sum fun d _ => ?_
  rw [dropped]
  split
  · rename_i hd
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr hd.1.le) ha) (div_nonneg (tau_nn _) (by positivity))
  simp

#print axioms atom_product
#print axioms rankin

end ZwsAudit.Rougher
end
