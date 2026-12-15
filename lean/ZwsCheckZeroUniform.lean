import ZwsCheckZeroSmall
import ZwsCheckZeroGauge
import ZwsCheckZeroEuler

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def constant (H K : ℝ) := 3*(H+2)+22 + 2*(2*K+3+cap)
def family (n u : ℕ) (x : ℝ) :=
  1 ≤ x ∧ x ≤ gauge n ∧ (gauge n:ℝ)^400 ≤ u ∧
    (u:ℝ)^2 * Real.log n ^ 3 * x ≤ Real.sqrt n

def error (n a b u : ℕ) :=
  exactPairs n a b + centered n a b u - expected a b * sigma n

theorem strong (hw : Window n a b) (ev : Even n) (hs : Scale n u v x)
    (h : GoodTheta K) (hK : 0 ≤ K) (hr : GoodRows n a b (H * apErr n)) (hH : 0 ≤ H)
    (hu : 2 ≤ u) (hl : 1 ≤ Real.log u) (hdu : u*u ≤ a) (hb : b+u<n) :
    |error n a b u| ≤ constant H K * ((n:ℝ)/x) := by
  rw [error,← binary_sigma hs.test.pos ev,constant,add_mul]
  obtain ⟨h1,h2⟩ := hs.enough
  exact (quantitative_center hw hs.test h1 h2 h hK hr (by unfold apErr; positivity) hu hl hdu hb).trans
    (add_le_add (hs.typeI_est hH) (hs.typeII_est hK))

theorem scale_ready :
    ∀ᶠ n : ℕ in atTop, ∀ {u : ℕ} {x : ℝ}, family n u x →
      Scale n u (gauge n) x ∧ 2 ≤ u ∧ 1 ≤ Real.log u ∧ 16*u*u ≤ n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (logNatTop.eventually (eventually_ge_atTop 1))
  filter_upwards [eventually_restricted,log_below 1 1,logNatTop.eventually (eventually_ge_atTop 16),
    logNatTop.eventually (eventually_ge_atTop (M:ℝ))] with n hz h hl hm
  rw [one_mul,pow_one] at h
  intro u x hx
  obtain ⟨hx1,hx2,h1,h2⟩ := hx
  have hs : Scale n u (gauge n) x := ⟨hz,by linarith,h,root_small _,
    Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h1),by linarith,hx2,h2⟩
  have hg : Real.log n ≤ u := h.trans (Nat.cast_le.mpr hs.u_ge)
  have hu : 2 ≤ u := by exact_mod_cast (by linarith : (2:ℝ) ≤ u)
  have ht : M ≤ u := by exact_mod_cast (hm.trans hg)
  refine ⟨hs,hu,hM _ ht,?_⟩
  have hl' := Real.log_natCast_nonneg n
  have he : 16 ≤ Real.log n ^ 3 * x := hl.trans ((le_self_pow₀ (by linarith : 1 ≤ Real.log n)
    (by decide : 3 ≠ 0)).trans (le_mul_of_one_le_right (by positivity) hx1))
  have hr := (mul_le_mul_of_nonneg_left he (sq_nonneg (u:ℝ)))
  have hh : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity,by
    have h3 : (1:ℝ) ≤ n := by exact_mod_cast hz.pos
    nlinarith only [h3]⟩
  have h3 : (16:ℝ) * u * u ≤ n := by linarith only [hh,h2,hr]
  exact_mod_cast h3

theorem uniform (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b u : ℕ} {x : ℝ},
      Upper n a b → family n u x → |error n a b u| ≤ C * ((n:ℝ)/x) := by
  obtain ⟨H,hH,hr⟩ := rows g
  obtain ⟨K,hK,hg⟩ := theta_row g
  refine ⟨constant H K,by unfold constant; have := cap_nn; positivity,?_⟩
  filter_upwards [scale_ready] with n ht
  intro ev a b u x hw hf
  obtain ⟨hs,hu,hl,hdu⟩ := ht hf
  have hd : 16*(u*u) ≤ n := by rwa [← mul_assoc]
  have hu' : u ≤ u*u := Nat.le_mul_of_pos_left u (by omega)
  have hl' := hw.1.lower
  have hb' := hw.2
  exact strong hw.1 ev hs hg hK.le (hr hw.1) hH.le hu hl (by omega) (by omega)

#print axioms strong
#print axioms scale_ready
#print axioms uniform

end ZwsAudit.Zero
end
