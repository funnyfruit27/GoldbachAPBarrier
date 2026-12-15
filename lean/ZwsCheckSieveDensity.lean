import ZwsCheckSieveLocal

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

def large (n : ℕ) := (factors n).filter (fun p => p ∉ head (Real.log n))

theorem large_spec (hl : 4 ≤ Real.log n) (hp : p ∈ large n) :
    p.Prime ∧ p ∣ n ∧ Real.log n < p := by
  obtain ⟨hf,hx⟩ := mem_filter.mp hp
  obtain ⟨h1,h2,-⟩ := corr_spec hf
  exact ⟨h1,h2,lt_of_not_ge (fun h => hx ((mem_head (by linarith : 0 ≤ Real.log n)).mpr ⟨h,h1⟩))⟩

theorem large_bound (hn : 1 ≤ n) (hl : 4 ≤ Real.log n) :
    ∏ p ∈ large n, corr p ≤ Real.exp 2 := by
  calc
    _ ≤ ∏ p ∈ large n, Real.exp (2*(Real.log p / p)) := by
      refine prod_le_prod₀ (fun p hp =>
        zero_le_one.trans (corr_spec (mem_filter.mp hp).1).2.2.2) fun p hp => ?_
      have h := (large_spec hl hp).2.2
      have h1 : 1 ≤ Real.log p := by
        rw [Real.le_log_iff_exp_le (by linarith : (0:ℝ)<p)]
        linarith [Real.exp_one_lt_d9]
      have h2 : (0:ℝ) < p-2 := by linarith
      have h3 : (0:ℝ) < p := by linarith
      refine le_trans ?_ (Real.add_one_le_exp _)
      calc
        _ = 1/(p-2:ℝ) + 1 := by unfold corr; field_simp; ring
        _ ≤ 2/(p:ℝ) + 1 := by
          apply add_le_add_left
          exact (div_le_div_iff₀ h2 h3).mpr (by linarith)
        _ ≤ _ := by
          rw [← mul_div_assoc]
          exact add_le_add_left (div_le_div_of_nonneg_right (by linarith) h3.le) _
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]
      have ht := prime_tail (n:=n) (S:=large n) (by linarith) hn
        (fun _ hp => large_spec hl hp)
      linarith

theorem strip (hn : 1 ≤ n) (hl : 4 ≤ Real.log n) :
    sigma n ≤ 2 * Real.exp 2 * ((∏' p : ℕ, twin p) * truncCorr n (head (Real.log n))) := by
  have hi : head (Real.log n) ∩ factors n =
      (factors n).filter (· ∈ head (Real.log n)) := by ext; simp [and_comm]
  have hc : 0 ≤ truncCorr n (head (Real.log n)) := prod_nonneg fun _ hp =>
    zero_le_one.trans (corr_spec (mem_inter.mp hp).2).2.2.2
  have ht : 0 ≤ ∏' p : ℕ, twin p := by
    rw [product_eq]
    exact (by norm_num : (0:ℝ) ≤ 1/2).trans primeProduct_lower
  have hh : (∏ p ∈ factors n, corr p) =
      truncCorr n (head (Real.log n)) * ∏ p ∈ large n, corr p := by
    rw [truncCorr, hi]
    exact (prod_filter_mul_prod_filter_not _ _ _).symm
  change 2 * (∏' p : ℕ, twin p) * (∏ p ∈ factors n, corr p) ≤ _
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_left (large_bound hn hl) (mul_nonneg ht hc)]

theorem density_uniform : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∀ P ⊆ head (Real.log n), c * sigma n ≤ Real.log (Real.log n) * density (localMass n) P := by
  let z := Real.exp (-Real.eulerMascheroniConstant)
  have hz : 0 < z := Real.exp_pos _
  refine ⟨z / (4*Real.exp 2), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := mertens_third_theorem_tendsto.comp ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 4),
    hlim.eventually (lt_mem_nhds (show z/2 < z by linarith))] with n hn hl hu
  intro he P hP
  let S := head (Real.log n)
  have hb : z/2 ≤ Real.log (Real.log n) * base S := le_of_lt hu
  have hs (p) (hp : p ∈ S) := (Nat.mem_primesLE.mp hp).2
  have hc : 0 ≤ (∏' p : ℕ, twin p) * truncCorr n S := by
    rw [product_eq]
    exact mul_nonneg ((by norm_num : (0:ℝ)≤1/2).trans primeProduct_lower)
      (prod_nonneg fun p hp => zero_le_one.trans (corr_spec (mem_inter.mp hp).2).2.2.2)
  have h0 : 0 ≤ Real.log (Real.log n) := Real.log_nonneg (by linarith)
  have hm : density (localMass n) S ≤ density (localMass n) P :=
    prod_le_prod_of_subset_of_le_one₀ hP
      (fun p hp => sub_nonneg.mpr ((mass_bounds he (hs p hp)).2.1.trans (by norm_num)))
      (fun p _ _ => sub_le_self _ (mass_nonneg _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((density_base he hs).trans hm) h0)
  have := mul_le_mul_of_nonneg_right hb hc
  have ha := mul_le_mul_of_nonneg_left (strip hn hl)
    (by positivity : (0:ℝ) ≤ z / (4*Real.exp 2))
  refine ha.trans ?_
  change z/(4*Real.exp 2) * (2 * Real.exp 2 * ((∏' p : ℕ, twin p) * truncCorr n S)) ≤ _
  field_simp
  linarith

#print axioms large_bound
#print axioms strip
#print axioms density_uniform

end ZwsAudit.Sieve
end
