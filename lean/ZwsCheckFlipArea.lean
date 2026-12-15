import ZwsCheckFlipPrice

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

def area (x : ℝ) := 4*(Real.log x - Real.log (1-x) + 1/(1-x))

def excess (t x : ℝ) := (2-x)*(x-t)/(t*(1-x)^2*(1-t))

theorem compare_fee (ht : 0 < t) (hx : t < x) (hu : x ≤ 1/2) :
    sectorFee t x ≤ area x - area t + 4 * excess t x * (x-t) := by
  have hx' := ht.trans hx
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 1-t := by linarith
  have h3 : 0 < 2-x := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hx' ht)
  have hr := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at hr
  have h0 : sectorFee t x =
      4*Real.log (x/t) + 4*x*(2-x)/(1-x)^2*Real.log (x/t) := by
    unfold sectorFee
    field_simp
    ring
  have h4 := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 4*x*(2-x)/(1-x)^2 by positivity)
  rw [h0]
  refine (add_le_add le_rfl h4).trans ?_
  rw [Real.log_div hx'.ne' ht.ne']
  have h5 : 4*x*(2-x)/(1-x)^2*(x/t-1) =
      4*(1-(1-x)/(1-t)+1/(1-x)-1/(1-t))+4*excess t x*(x-t) := by
    unfold excess
    field_simp
    ring
  rw [h5,area,area]
  linarith only [hr]

theorem fee_cell (ht : 0 < t) (hx : t < x) (hu : x ≤ 1/2) (he : 0 < ε)
    (hd : 64*(x-t) < ε*t) :
    sectorFee t x < area x - area t + ε * (x-t) := by
  have h1 : 1/2 ≤ 1-x := by linarith
  have h2 : 1/2 ≤ 1-t := by linarith
  have h3 : 1/8 ≤ (1-x)^2 * (1-t) := by
    have hh : (1/2:ℝ)^2 * (1/2) ≤ (1-x)^2 * (1-t) := by gcongr
    linarith only [hh]
  have h4 : 4 * excess t x < ε := by
    have ha : 0 < 1-x := by linarith
    have hb : 0 < 1-t := by linarith
    rw [excess,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left h3 (mul_pos he ht).le
    nlinarith only [hh,hd,mul_pos (ht.trans hx) (sub_pos.mpr hx)]
  exact (compare_fee ht hx hu).trans_lt
    (add_lt_add_right (mul_lt_mul_of_pos_right h4 (sub_pos.mpr hx)) _)

#print axioms compare_fee
#print axioms fee_cell

end ZwsAudit.Flip
end
