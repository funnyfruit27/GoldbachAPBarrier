import ZwsCheckRougherEuler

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

def smoothSet (n : ℕ) (α : ℝ) (U : Finset ℕ) : Prop :=
  U ⊆ Cap.primesTo n ∧ ∀ p ∈ U, log p * α ≤ 1

lemma smoothSet.primes (hs : smoothSet n α U) (p : ℕ) (hp : p ∈ U) : Nat.Prime p :=
  (mem_filter.mp (hs.1 hp)).2

theorem price_exp (hs : smoothSet n α U) (ha : 0 ≤ α) (Q : ℕ) :
    (Q:ℝ)^α * price n (dropped (modulus U) Q) ≤ exp (6 * Rise.reciprocal n) := by
  have hx := rankin (mod_pos hs.primes) ha Q n
  rw [atom_product α hs.primes] at hx
  refine hx.trans ?_
  let f (p : ℕ) : ℝ := (p:ℝ)^α * (2/p)
  have hy : ∑ p ∈ U, f p ≤ 6 * Rise.reciprocal n := by
    unfold Rise.reciprocal
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs.1 (by intros;positivity))
    refine sum_le_sum fun p hp => ?_
    have hp' := (hs.primes p hp).pos
    have hu : (p:ℝ)^α ≤ 3 := by
      rw [Real.rpow_def_of_pos (by positivity)]
      exact (exp_le_exp.mpr (hs.2 p hp)).trans exp_one_lt_three.le
    exact (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 2/p)).trans_eq (by ring)
  exact (Real.prod_one_add_le_exp_sum U (f:=f) (fun i => by unfold f; positivity)).trans
    (exp_le_exp.mpr hy)

theorem price_control : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 ≤ α →
    ∀ U : Finset ℕ, smoothSet n α U → ∀ Q : ℕ,
      (Q:ℝ)^α * price n (dropped (modulus U) Q) ≤ K * log n ^ 6 := by
  obtain ⟨x,C,_,hx⟩ := Rise.mertens_global
  refine ⟨exp (6*(x+C)),exp_pos _,fun n hn α ha U hs Q => (price_exp hs ha Q).trans ?_⟩
  have ht : 0 < log n := log_pos (by exact_mod_cast (by omega : 1 < n))
  have hu := (abs_le.mp (hx n hn)).2
  calc
    _ ≤ exp (6*(x+C) + (↑(6:ℕ):ℝ)*log (log n)) := exp_le_exp.mpr
      (by norm_num; linarith only [hu])
    _ = _ := by rw [exp_add,exp_nat_mul,exp_log ht]

#print axioms price_exp
#print axioms price_control

end ZwsAudit.Rougher
end
