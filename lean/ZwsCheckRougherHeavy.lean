import ZwsCheckRougherPattern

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

def hAtom (α : ℝ) (d : ℕ) : ℝ := atomPrice α d * tau d ^ 2

lemma hAtom_mul (α : ℝ) (hh : a.Coprime b) :
    hAtom α (a*b) = hAtom α a * hAtom α b := by
  simp only [hAtom,atom_mul α hh,tau,hh.card_divisors_mul,Nat.cast_mul]
  ring

lemma hAtom_prime (α : ℝ) (hp : Nat.Prime p) :
    ∑ d ∈ p.divisors, hAtom α d = 1 + (p:ℝ)^α * (8/p) := by
  rw [hp.divisors,sum_pair hp.one_lt.ne]
  simp [hAtom,atomPrice,tau,hp.divisors,hp.one_lt.ne]
  ring

lemma hAtom_product (α : ℝ) (hs : ∀ p ∈ U, Nat.Prime p) :
    ∑ d ∈ (modulus U).divisors, hAtom α d =
      ∏ p ∈ U, (1 + (p:ℝ)^α * (8/p)) := by
  induction U using Finset.induction_on with
  | empty => simp [modulus,hAtom,atomPrice,tau]
  | @insert p V hp ih =>
    have hs' : ∀ q ∈ V, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hp' := hs p (mem_insert_self ..)
    have hc : p.Coprime (modulus V) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp' (hs' q hq)).mpr (fun e => hp (e.symm ▸ hq))
    have hm : modulus (insert p V) = p * modulus V := prod_insert hp
    rw [prod_insert hp,hm,over_divisors (f:=hAtom α) (by simp [hAtom,atomPrice])
      (by simp [hAtom,atomPrice,tau]) (fun h => hAtom_mul α h) hc,ih hs',hAtom_prime α hp']

theorem price_heavy (hM : 1 ≤ M) (ha : 0 ≤ α) (Q n : ℕ) :
    (Q:ℝ)^(α/2:ℝ) * price n (heavy M Q) ≤ ∑ d ∈ M.divisors, hAtom α d := by
  rw [price,mul_sum]
  have hs : (Icc 1 n).filter (fun d => Q < d^2 ∧ d ∣ M) ⊆ M.divisors :=
    fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2.2,by omega⟩
  have hnn (d : ℕ) : 0 ≤ hAtom α d := mul_nonneg (atom_nn _ _) (sq_nonneg _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => hnn d))
  rw [sum_filter]
  refine sum_le_sum fun d _ => ?_
  unfold heavy
  split
  · rename_i hd
    have ht := tau_nn d
    have hu : (Q:ℝ)^(α/2:ℝ) ≤ (d:ℝ)^α := by
      have hv : (Q:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hd.1.le
      refine (rpow_le_rpow (by positivity) hv (by positivity : 0 ≤ α/2)).trans_eq ?_
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
      norm_num [two_mul]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by unfold hAtom atomPrice;ring)
  simp

#print axioms hAtom_product
#print axioms price_heavy

end ZwsAudit.Rougher
end
