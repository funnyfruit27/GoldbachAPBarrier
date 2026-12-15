import ZwsCheckCubeProduct

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def prim (Z : ℕ) := (Icc 1 Z).filter Nat.Prime

lemma basic_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ prim ⌊x⌋₊, sqrt (log p) / (p:ℝ)) ≤ 12 * sqrt (log x) := by
  by_cases h : 2 ≤ x
  · exact sum_sqrt_log_div_prime_le x h
  have hu : prim ⌊x⌋₊ = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => h ?_
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    exact le_trans (by exact_mod_cast hpr.two_le : (2:ℝ) ≤ p)
      ((Nat.cast_le.mpr (mem_Icc.mp hp).2).trans (Nat.floor_le (by linarith)))
  rw [hu,sum_empty]
  positivity

lemma low_term (n j q : ℕ) :
    envelope n j q / q ≤ 2 * sqrt (ampl j / log n) * (sqrt (log q) / q) := by
  have he : ampl j * coordinate n q = (ampl j / log n) * log q := by
    unfold coordinate;ring
  have hn := Real.log_natCast_nonneg n
  have h := ampl_pos j
  rw [envelope,he,Real.sqrt_mul (by positivity),← mul_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg q)

lemma low_exp (hn : 3 ≤ n) (j : ℕ) :
    (∑ q ∈ prim (Cap.level n (period j)), envelope n j q / q) ≤ 24 := by
  let x := (n:ℝ)^(period j)
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hx : 1 ≤ x := Real.one_le_rpow hn'.le (period_pos j).le
  have hp := ampl_pos j
  have hl := Real.log_pos hn'
  have h1 := basic_sqrt hx
  have h2 : sqrt (ampl j / log n) * sqrt (log x) = 1 := by
    unfold x
    rw [← Real.sqrt_mul (by positivity),Real.log_rpow (zero_lt_one.trans hn'),div_mul_eq_mul_div,← mul_assoc,
      product_period,one_mul,div_self hl.ne',Real.sqrt_one]
  refine le_trans (sum_le_sum (s:=prim (Cap.level n (period j))) (fun q _ => low_term n j q)) ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * sqrt (ampl j / log n))).trans
    (by linarith only [h2])

#print axioms basic_sqrt
#print axioms low_exp

lemma cost_exp (hn : 3 ≤ n) (j : ℕ) :
    localExp n j ≤ 24 + 2 * (Rise.reciprocal n - Rise.reciprocal (Cap.level n (period j))) := by
  let y := Cap.level n (period j)
  have h1 : y ≤ n := Nat.floor_le_of_le
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n) : (1:ℝ) ≤ n) (period_one j))
  have hs : prim y ⊆ prim n := filter_subset_filter _ (Icc_subset_Icc le_rfl h1)
  have hp (b : ℕ) : Rise.reciprocal b = ∑ q ∈ prim b, (q:ℝ)⁻¹ := by
    unfold Rise.reciprocal
    have hh : Cap.primesTo b = prim b := by
      ext p
      simp only [mem_filter,mem_Icc,Cap.primesTo,prim]
      exact ⟨fun h => ⟨⟨h.2.pos,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2⟩⟩
    rw [hh]
  change (∑ p ∈ prim n, envelope n j p / p) ≤ 24 + 2 * (Rise.reciprocal n - Rise.reciprocal y)
  rw [← sum_sdiff hs,add_comm,hp,hp,← sum_sdiff_eq_sub hs,mul_sum]
  refine add_le_add (low_exp hn j) (sum_le_sum fun q _ => ?_)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)

theorem uniform_exp :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 3 ≤ n → ∀ j : ℕ, exp (localExp n j) ≤ D * ampl j ^ 2 := by
  obtain ⟨K,hK⟩ := Rise.reciprocal_cost
  refine ⟨exp (24+2*K),by positivity,fun n hn j => ?_⟩
  have h := hK n hn _ (period_pos j)
  have h1 := cost_exp hn j
  unfold period at h h1
  rw [log_inv] at h
  apply (Real.log_le_log_iff (by positivity) (by have := ampl_pos j;positivity)).mp
  rw [log_exp,log_mul (by positivity) (pow_ne_zero _ (ampl_pos j).ne'),log_exp,log_pow]
  push_cast
  linarith only [h,h1]

#print axioms cost_exp
#print axioms uniform_exp

end ZwsAudit.Cube
end
