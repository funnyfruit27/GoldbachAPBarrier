import ZwsCheckMirrorAbel

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

def localModel (n q : ℕ) (a : ℤ) (f : ℕ → ℂ) (x : ℝ) :=
  (μ q:ℂ)/q.totient * wave n f (x-a/q)

def weightFit (n M : ℕ) (u : ℝ) :=
  ∀ q ∈ Icc 1 M, ∀ a ∈ coprimeResidues q, ∀ x ∈ majorArc q a ((n:ℝ)/M),
    ∀ f : ℕ → ℂ, band n f →
    ‖response n f x - localModel n q a f x‖ ≤ variation n f * u

theorem weighted_sw (A K : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ M : ℕ, 1 ≤ M → (M:ℝ) ≤ Real.log n ^ A → weightFit n M (n/Real.log n ^ K) := by
  obtain ⟨j,hj⟩ := eventually_atTop.1
    (siegelWalfisz_primeExpSum_log_saving siegelWalfisz (2*A) (2*K))
  obtain ⟨l,hl⟩ := eventually_atTop.1 (Sampling.log_nat_top.eventually (eventually_ge_atTop 2))
  filter_upwards [eventually_ge_atTop (16:ℕ),eventually_ge_atTop (4*j),
    eventually_ge_atTop (4*l)] with n hn e t M v r q hq a ha x hx f h
  have z := vanishes h (by omega)
  rw [localModel,response_jumps z,wave_jumps z,mul_sum,←sum_sub_distrib]
  simp_rw [mul_left_comm ((μ q:ℂ)/q.totient) (jump f _) (mainExpSum _ _),←mul_sub]
  refine variation_bound _ _ ?_
  intro i hi d
  obtain ⟨ip,iy⟩ := band_jump h (by omega) hi d
  have l₂ : 2 ≤ Real.log i := hl i (by omega)
  have u : n ≤ i^2 := by nlinarith [show 4 ≤ i by omega]
  have nr : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have g := Real.log_le_log nr (show (n:ℝ) ≤ (i:ℝ)^2 by exact_mod_cast u)
  rw [Real.log_pow] at g
  push_cast at g
  have l₁ : Real.log n ≤ Real.log i ^ 2 := by nlinarith
  have b (D : ℕ) : Real.log n ^ D ≤ Real.log i ^ (2*D) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Real.log_natCast_nonneg _) l₁ D
  have wi := (mem_range.mp hi).le
  have xl := subarc ip wi v (mem_Icc.mp hq).1 a hx
  have k := hj i (by omega) M v (r.trans (b A)) q hq a ha x xl
  have y : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  exact k.trans (div_le_div₀ (by positivity) (by exact_mod_cast wi) (by positivity) (b K))

theorem model_bound (hq : 1≤q) (a : ℤ) (u : f n=0) (x : ℝ) :
    ‖localModel n q a f x‖ ≤ variation n f * n := by
  have hmu : ‖(μ q:ℂ)‖ ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or q with h | h | h <;> rw [h] <;> norm_num
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have b : ‖(μ q:ℂ)‖ / q.totient ≤ 1 := (div_le_one (by linarith)).mpr (hmu.trans hφ)
  rw [localModel,norm_mul,norm_div,Complex.norm_natCast]
  exact (mul_le_of_le_one_left (norm_nonneg _) b).trans (wave_bound u _)

#print axioms weighted_sw
#print axioms model_bound

end ZwsAudit.Mirror
end
