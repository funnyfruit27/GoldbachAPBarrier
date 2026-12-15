import ZwsCheckFlipSetup
import ZwsCheckFlipSmall

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

def coeff (α ε : ℝ) := (1+ε)^3/α+ε

def switchedRow (n r : ℕ) (α : ℝ) :=
  sumPr n (n/2) (5*n/8) (floorCut n α) r

theorem combine (hl : 0 < Real.log n) (ev : Even n) (hn : 72 ≤ n)
    (ha : 0 < α) (he : 0 < ε) (hs : Cap.scale r ≤ 1+ε)
    (hw : width n (n/2) (5*n/8) (floorCut n α) r * r ≤ (1+ε)*expected (n/2) (5*n/8))
    (hc : K * (Real.log n * r) ≤ ε * bench n) :
    (width n (n/2) (5*n/8) (floorCut n α) r * ((1+ε)*sigma n*Cap.scale r) /
      (α*Real.log n) + K)*(Real.log n*r) ≤ coeff α ε * bench n := by
  have he1 : 0 ≤ sigma n := zero_le_one.trans (sigma_ge (by omega) ev)
  have h1 : 0 ≤ sigma n*Cap.scale r := mul_nonneg he1 (scale_nn r)
  have h2 := mul_le_mul_of_nonneg_right hw h1
  have h3 : 0 ≤ expected (n/2) (5*n/8) := le_trans (by positivity) (mid_width hn)
  have h4 := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (1+ε) * expected (n/2) (5*n/8)*sigma n by positivity)
  rw [coeff,add_mul,add_mul (_ / α) ε]
  refine add_le_add ?_ hc
  rw [bench]
  field_simp
  linarith only [h2,h4]

theorem rows_uniform (g : Global) (ht : 0 < t) (hx : x ≤ 1/2)
    (ha : 0 < α) (ha' : α < 1/4) (hb : 4*α+x < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ factorsAt n t x,
      switchedRow n r α * (Real.log n * r) ≤ coeff α ε * bench n := by
  obtain ⟨K,hK,h⟩ := theta_row g
  obtain ⟨U,hu,hc⟩ := select_primes he
  filter_upwards [whole_window,uniform h hK.le ht hx ha ha' hu,width_regular he,
    scale_at_large he ht x,charged U hK.le hx hb he t,eventually_ge_atTop 72]
    with n hw hc' hw' hs hh hn ev r hr
  have ha1 := (hw ev).1
  have h1 := (in_factors.mp hr).1.pos
  obtain ⟨hA,h2,h3⟩ := hc' ev ha1 r hr
  have h4 := switched hA h2 h3
  have h5 := main_bound hA hu hc rfl ha
  have h6 : Cap.errors n (Cap.level n α) (sieve U n) (lineE n r K) ≤ amount n U K α r := by
    rw [amount,Cap.errors,Cap.errors,expense,expense]
    have hh' := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (card_le_card (pre_subset U n))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh' (sq_nonneg _)) (lineE_nn n r hK.le)) (sq_nonneg _)
  have hl : 0 < Real.log n := by linarith only [ha1.high]
  have h7 := hw' ha1 h1 (near_root (by omega) hx hr) (floorCut n α)
  exact (mul_le_mul_of_nonneg_right (h4.trans (add_le_add h5 h6)) (by positivity)).trans
    (combine hl ev hn ha he (hs r hr) h7 (hh ev r hr))

#print axioms rows_uniform

end ZwsAudit.Flip
end
