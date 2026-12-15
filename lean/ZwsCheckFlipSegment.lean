import ZwsCheckFlipRows
import ZwsCheckFlipHarmonic
import ZwsCheckFlipTransfer

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

def segment (n : ℕ) (t x : ℝ) := Real.log n * ∑ r ∈ factorsAt n t x, Cap.row n (n/2) (5*n/8) r 0

theorem segment_join (hn : 1 ≤ n) (h1 : t ≤ H) (h2 : H ≤ x) :
    segment n t H + segment n H x = segment n t x := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h3 := Real.rpow_le_rpow_of_exponent_le hn' h1
  have h4 := Real.rpow_le_rpow_of_exponent_le hn' h2
  have hd : Disjoint (factorsAt n t H) (factorsAt n H x) := by
    intro S hs ht r hr
    exact ((in_factors.mp (ht hr)).2.1.not_ge (in_factors.mp (hs hr)).2.2.1).elim
  have he : factorsAt n t H ∪ factorsAt n H x = factorsAt n t x := by
    ext r
    simp only [mem_union,in_factors]
    refine ⟨?_,fun h => ?_⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.1,h.2.2.1.trans h4,h.2.2.2⟩
      exact ⟨h.1,h3.trans_lt h.2.1,h.2.2⟩
    rcases le_or_gt (r:ℝ) ((n:ℝ)^H) with hh|hh
    · exact Or.inl ⟨h.1,h.2.1,hh,h.2.2.2⟩
    exact Or.inr ⟨h.1,hh,h.2.2⟩
  rw [segment,segment,segment,← mul_add,← sum_union hd,he]

def price (t x ε α : ℝ) := coeff α ε / (1-x-ε) * (Real.log (x/t)+ε)

theorem product_limit (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log 4 ≤ ε * Real.log n := by
  filter_upwards [logNatTop.eventually (eventually_ge_atTop (Real.log 4/ε))] with n hn
  exact (div_le_iff₀' he).mp hn

theorem segment_linear (g : Global) (ht : 0 < t) (hx : t ≤ x) (hv : x ≤ 1/2)
    (ha : 0 < α) (ha' : α < 1/4) (hb : 4*α+x < 1) (he : 0 < ε)
    (hα : α+1/4 < 1-x-ε) :
    ∀ᶠ n : ℕ in atTop, Even n → segment n t x ≤ price t x ε α * bench n := by
  have hd : 0 < 1-x-ε := by linarith
  have hc : 0 < coeff α ε := by unfold coeff;positivity
  filter_upwards [whole_window,rows_uniform g ht hv ha ha' hb he,
    upper_recip ht hx he,product_limit he,eventually_ge_atTop 72] with n hw h hm h4 hn ev
  have hB := Hinge.bench_pos hn ev
  have hl : 0 < Real.log n := by linarith only [(hw ev).1.high]
  have hu (r : ℕ) (hr : r ∈ factorsAt n t x) :
      Real.log n * Cap.row n (n/2) (5*n/8) r 0 ≤ coeff α ε / (1-x-ε) * bench n * (r:ℝ)⁻¹ := by
    have hpr : 0 < (r:ℝ) := by exact_mod_cast (in_factors.mp hr).1.pos
    have hs := transfer (hw ev) h4 hα hr
    have ht' := (mul_le_mul_of_nonneg_right hs
      (show 0 ≤ Real.log n * (r:ℝ) by positivity)).trans (h ev r hr)
    field_simp
    linarith only [ht']
  rw [segment,mul_sum]
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum,price,mul_right_comm _ (Real.log (x/t)+ε)]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

#print axioms segment_join
#print axioms segment_linear

end ZwsAudit.Flip
end
