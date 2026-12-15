import ZwsCheckPositiveRoots

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {P S T : Finset ℕ} {J : Finset (Finset ℕ)}

theorem powerset_bound (hp : ∀ p ∈ S, Nat.Prime p) : S.powerset.card ≤ modulus S := by
  rw [card_powerset,modulus,← prod_const]
  exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p h => (hp p h).two_le

theorem local_moment (hw : Window n a b) (hr : 1 ≤ r) (hp : ∀ p ∈ S, Nat.Prime p)
    (hh : survives S r) (u : ℕ) :
    |(∑ s ∈ zone n a b u r, ∏ p ∈ S, forbidden n r s p) -
      width n a b u r * (∏ p ∈ S, frequency n p)| ≤ 2 * modulus S := by
  unfold forbidden frequency
  simp_rw [prod_add]
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2:ℝ)
    (fun T hT => pair_moment hw hr hp hh (mem_powerset.mp hT) u)).trans ?_)
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (powerset_bound hp)) (by norm_num)

theorem point_error (hw : Window n a b) (hr : 1 ≤ r)
    (hJ : ∀ S ∈ J, S ⊆ P) (hp : ∀ p ∈ P, Nat.Prime p) (hh : survives P r)
    (hs : ∀ S ∈ J, (modulus S:ℝ) ≤ x) (hc : (J.card:ℝ) ≤ x) (u : ℕ) :
    |(∑ s ∈ zone n a b u r, alt J (forbidden n r s)) -
      width n a b u r * alt J (frequency n)| ≤ 2 * x^2 := by
  have hx := (Nat.cast_nonneg _).trans hc
  unfold alt
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2*x) ?_).trans ?_)
  · intro S hS
    have h1 : ∀ p ∈ S, Nat.Prime p := fun p h => hp p (hJ S hS h)
    have h2 : survives S r := fun p h => hh p (hJ S hS h)
    rw [← mul_sum,mul_left_comm (width _ _ _ _ _),← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,
      one_pow,one_mul]
    exact (local_moment hw hr h1 h2 u).trans (mul_le_mul_of_nonneg_left (hs S hS) (by norm_num))
  rw [nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hc hx]

#print axioms local_moment
#print axioms point_error

end ZwsAudit.Positive
end
