import ZwsCheckHingeRepeated
import ZwsCheckHingeMoment

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {S : Finset ℕ}

theorem mark_cost (hw : Window n a b) (hxy : x ≤ y) (hy : y ≤ 1) (ht : 0 < t)
    (hs : S ⊆ samples a b) (hS : ∀ p ∈ S, clean n t (n-p)) :
    variation n S (spline x y) ≤ (S.card:ℝ) * (2^⌊1/t⌋₊ * Real.log n^2) := by
  have hn := hw.large
  have hl : 0 < Real.log n := by linarith only [hw.high]
  rw [variation,mul_sum]
  calc
    _ ≤ ∑ _p ∈ S, (2:ℝ)^⌊1/t⌋₊ * Real.log n^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h1,h2,h3,h4⟩ := inside hw (hs hp)
      have hr := rank_card (by omega : 0 < n-p) h2.le (by omega) ht (hS p hp)
      rw [abs_mul,logWeight,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast h3))]
      have hlog := Real.log_le_log (by exact_mod_cast h3 : (0:ℝ)<p) (Nat.cast_le.mpr h4)
      have hm := (mark_le hl hxy hy (by omega : 0 < n-p)).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hr)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul hlog hm (abs_nonneg _) hl.le) hl.le).trans ?_
      exact le_of_eq (by ring)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem repeated_small (ht : 0 < t) (hu : t ≤ 1) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {a b : ℕ}, Window n a b →
    ∀ {x y : ℝ}, band x y → ∀ S ⊆ samples a b,
    (∀ p ∈ S, clean n t (n-p) ∧ ¬Squarefree (n-p)) →
    variation n S (spline x y) ≤ tol n j := by
  let C : ℝ := 2^⌊1/t⌋₊
  filter_upwards [slow (2*C) (2+j) ht] with n h a b hw x y hxy S hs hr
  have hn := hw.large
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hl : 0 < Real.log n := by linarith only [hw.high]
  let u := ⌊(n:ℝ)^t⌋₊
  have hu1 : 1 ≤ u := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hn1 ht.le)
  have hu2 : u ≤ n :=
    Nat.floor_le_of_le (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hu)
  have hu3 : 0 < (u:ℝ) := by exact_mod_cast hu1
  have hu4 : (n:ℝ)^t ≤ 2*u := by
    have hh : (n:ℝ)^t < (u:ℝ)+1 := Nat.lt_floor_add_one _
    have : (1:ℝ) ≤ u := by exact_mod_cast hu1
    linarith
  have hc := repeated_count hw hs hu1 hu2 (fun p hp =>
    ⟨Nat.floor_lt (by positivity) |>.mpr (hr p hp).1,(hr p hp).2⟩)
  refine (mark_cost hw hxy.2.1.le (hxy.2.2.trans (by norm_num)) ht hs
    (fun p hp => (hr p hp).1)).trans ?_
  rw [tol,le_div_iff₀ (by positivity),mul_assoc,mul_assoc,← pow_add]
  have hh : C * Real.log n^(2+j) ≤ u := by
    calc
      _ ≤ (n:ℝ)^t / 2 := by rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]; linarith only [h]
      _ ≤ _ := by linarith only [hu4]
  refine (mul_le_mul hc hh (by positivity) (by positivity)).trans ?_
  exact le_of_eq (div_mul_cancel₀ _ hu3.ne')

#print axioms repeated_small

end ZwsAudit.Hinge
end
