import ZwsCheckPositiveProbe

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def height (n : ℕ) := Real.log (gauge n) / 32
def gate (n : ℕ) := Sieve.head (Real.exp (height n))

theorem height_top : Tendsto height atTop atTop :=
  (Real.tendsto_log_atTop.comp gauge_limit).atTop_div_const (by norm_num)

theorem gate_cost :
    ∀ᶠ n : ℕ in atTop, Real.log n * base (gate n) ≤ 262144 := by
  have hm := (mertens_third_theorem_tendsto.comp
    (Real.tendsto_exp_atTop.comp height_top)).eventually
    (gt_mem_nhds (show Real.exp (-Real.eulerMascheroniConstant) < 1 from
      Real.exp_lt_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])))
  filter_upwards [log_small,hm] with n hl ht
  change Real.log (Real.exp (height n)) * base (gate n) < 1 at ht
  rw [Real.log_exp,height] at ht
  rw [small,power,Nat.cast_pow,Real.log_pow] at hl
  norm_num at hl
  have hb := base_nonnegative (P:=gate n) fun p h => (Nat.mem_primesLE.mp h).2
  linarith only [mul_le_mul_of_nonneg_right hl hb,ht]

theorem gate_sub (hv : 1 ≤ gauge n) : gate n ⊆ pool n := by
  intro p hp
  obtain ⟨ht,hq⟩ := (mem_head (Real.exp_pos _).le).mp hp
  have hv' : (1:ℝ) ≤ gauge n := by exact_mod_cast hv
  refine probe_small hv ((mem_head (Nat.cast_nonneg _)).mpr ⟨ht.trans ?_,hq⟩)
  exact (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < gauge n)).mp (by
    rw [height]; linarith only [Real.log_nonneg hv'])

theorem gate_height (hp : p ∈ gate n) :
    Nat.Prime p ∧ ltSum p ≤ height n := by
  obtain ⟨ht,hq⟩ := (mem_head (Real.exp_pos _).le).mp hp
  exact ⟨hq,(Real.log_le_iff_le_exp (by exact_mod_cast hq.pos)).mpr ht⟩

theorem gate_level (hz : Restrict n (gauge n)) (hl : Real.log n ≤ gauge n) :
    Real.log n * level (height n) 40 ≤ (small n:ℝ) := by
  have hv := hz.large
  have h : level (height n) 40 ≤ (gauge n:ℝ)^6 := by
    have ht : (0:ℝ) < gauge n := by linarith
    rw [level,height,← Real.exp_log (by positivity : (0:ℝ) < (gauge n:ℝ)^6),
      Real.log_pow,Real.exp_le_exp]
    norm_num
    linarith only [Real.log_nonneg hv]
  refine (mul_le_mul hl h (Real.exp_pos _).le (Nat.cast_nonneg _)).trans ?_
  rw [small,power,Nat.cast_pow,mul_comm,← pow_succ]
  exact pow_le_pow_right₀ hv (by decide : 6+1 ≤ 8)

#print axioms gate_cost
#print axioms gate_level

end ZwsAudit.Positive
end
