import ZwsCheckSieveGap

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

def ltSum (p : ℕ) : ℝ := Real.log p
variable {P : Finset ℕ} {b : ℕ → Fin h} {a : ℕ → ℝ}

def partitionOK (P : Finset ℕ) (x : ℝ) (b : ℕ → Fin h) : Prop :=
  ∀ i ∈ P, ltSum i ≤ x / (2:ℝ)^(b i).val ∧ x / (2:ℝ)^(b i).val < 2 * ltSum i

theorem partition_exists (x : ℝ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ ltSum p ≤ x) :
    ∃ h : ℕ, 0 < h ∧ ∃ b : ℕ → Fin h, partitionOK P x b := by
  obtain ⟨u, hu⟩ := (eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_gt_atTop (x / Real.log 2))))
  let cond (p j : ℕ) := ltSum p * (2:ℝ)^j ≤ x
  let b (p : ℕ) : Fin (u+1) :=
    ⟨Nat.findGreatest (cond p) u, Nat.lt_succ_of_le (Nat.findGreatest_le _)⟩
  refine ⟨u+1, by omega, b, ?_⟩
  intro p hp
  obtain ⟨hpr, hl⟩ := hP p hp
  have h0 : cond p 0 := by simpa [cond] using hl
  have hc : cond p (b p).val := Nat.findGreatest_spec (Nat.zero_le u) h0
  have hnext : ¬ cond p ((b p).val+1) := by
    by_cases hk : (b p).val+1 ≤ u
    · exact Nat.findGreatest_is_greatest (P := cond p) (Nat.lt_succ_self _) hk
    have hs : Real.log 2 ≤ ltSum p :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hpr.two_le)
    have hx := (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
      (hu ((b p).val+1) (by omega))
    exact not_le.mpr (hx.trans_le (by
      rw [mul_comm (ltSum p)]
      exact mul_le_mul_of_nonneg_left hs (by positivity)))
  refine ⟨(le_div_iff₀ (by positivity)).mpr hc, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  have := not_le.mp (show ¬ ltSum p * (2:ℝ)^((b p).val+1) ≤ x from hnext)
  rw [pow_succ] at this
  linarith

theorem partition_weight (hx : 0 < x) (hb : partitionOK P x b)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (ha : ∀ p ∈ P, a p ≤ 2 / (p:ℝ)) (j : Fin h) :
    ∑ p ∈ box P b j, a p ≤ 8 := by
  let y := x / (2:ℝ)^j.val
  have hy : 0 < y := by unfold y; positivity
  have hr (p) (hp : p ∈ box P b j) :
      Nat.Prime p ∧ Real.log p ≤ y ∧ y < 2 * Real.log p := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have := hb p h1
    rw [h2] at this
    exact ⟨hP p h1, this⟩
  have hlog : ∑ p ∈ box P b j, Real.log p / p ≤ 2*y := by
    rw [← Real.log_exp y] -- only the final factor
    refine prime_head (Real.one_le_exp_iff.mpr hy.le) ?_
    intro p hp
    exact ⟨(hr p hp).1, (Real.log_le_iff_le_exp
      (by exact_mod_cast (hr p hp).1.pos)).mp (hr p hp).2.1⟩
  apply le_of_mul_le_mul_left _ hy
  calc
    _ = ∑ p ∈ box P b j, y * a p := mul_sum ..
    _ ≤ ∑ p ∈ box P b j, 4 * (Real.log p / p) := by
      refine sum_le_sum fun p hp => ?_
      refine (mul_le_mul_of_nonneg_left (ha p (mem_filter.mp hp).1) hy.le).trans ?_
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [(hr p hp).2.2]) (by positivity)
    _ ≤ _ := by rw [← mul_sum]; linarith

#print axioms partition_exists
#print axioms partition_weight

end ZwsAudit.Sieve
end
