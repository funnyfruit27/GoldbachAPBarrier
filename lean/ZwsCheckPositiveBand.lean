import ZwsCheckPositiveHarmonic

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def band (t : ℕ) := Ioc t (2*t)
def cleanBand (P : Finset ℕ) (t : ℕ) := (band t).filter (survives P)

theorem band_count (hd : 1 ≤ d) (t : ℕ) :
    |(∑ m ∈ band t, flag m d) - (t:ℝ)*((d:ℝ)⁻¹)| ≤ 2 := by
  rw [band,← div_eq_mul_inv]
  have h : expected t (2*t) = t := by unfold expected; push_cast; ring
  have hh := count_interval hd (by omega : t ≤ 2*t) 0
  rw [h] at hh
  simpa only [flag,← sum_boole,Nat.modEq_zero_iff_dvd] using hh

variable {P : Finset ℕ} {J : Finset (Finset ℕ)}

theorem band_error (hp : ∀ S ∈ J, ∀ p ∈ S, Nat.Prime p) (t : ℕ) :
    |(∑ r ∈ band t, alt J (flag r)) -
      (t:ℝ) * alt J (fun p => (p:ℝ)⁻¹)| ≤ 2 * J.card := by
  unfold alt
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2:ℝ) ?_).trans ?_)
  · intro S hS
    rw [← mul_sum,mul_left_comm (t:ℝ),← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,
      one_pow,one_mul,inv_mod]
    simp_rw [flag_mod _ (hp S hS)]
    exact band_count (mod_pos (hp S hS)) t
  rw [nsmul_eq_mul,mul_comm]

theorem band_upper (hx : 0 < x) (hp : ∀ p ∈ P, Nat.Prime p ∧ ltSum p ≤ x) (t : ℕ) :
    ((cleanBand P t).card:ℝ) ≤ 2 * t * base P + 2 * level x 40 := by
  have hP (p) (ht : p ∈ P) := (hp p ht).1
  have ha (p) (ht : p ∈ P) :
      0 ≤ (p:ℝ)⁻¹ ∧ (p:ℝ)⁻¹ ≤ 1/2 ∧ (p:ℝ)⁻¹ ≤ 2/(p:ℝ) := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hP _ ht).two_le
    rw [← one_div]
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h2,
      div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)⟩
  obtain ⟨h,hh,f,hf⟩ := partition_exists x hp
  have hm : budget 40 ≤ 1/2 := budget40.trans (by norm_num)
  have hb := partition_weight (a:=fun p => (p:ℝ)⁻¹) hx hf hP (fun i hi => (ha i hi).2.2)
  have hu := (bracket_error (t':=ltSum) 40 hh hx.le
    (fun i hi => ⟨(ha i hi).1,(ha i hi).2.1⟩)
    (fun i hi => ⟨prime_log (hP i hi),(hf i hi).1⟩) hb hm).2
  have h1 : alt (Sieve.top P f 40) (fun p => (p:ℝ)⁻¹) ≤ 2 * base P := by
    change _ ≤ (1+2*budget 40) * base P at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [hm]) (base_nonnegative hP))
  have h2 := (abs_le.mp (band_error (top_prime hP f 40) t)).2
  have h3 := level_card hh hx.le hP hf (top_sub P f 40)
  have h4 : ((cleanBand P t).card:ℝ) ≤ ∑ r ∈ band t, alt (Sieve.top P f 40) (flag r) := by
    rw [cleanBand,← sum_boole]
    exact sum_le_sum fun r _ => (mass_flag r P).symm.trans_le (top_bracket hh hx.le hP hf 40 r)
  linarith only [h2,h3,h4,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg t)]

#print axioms band_upper

end ZwsAudit.Positive
end
