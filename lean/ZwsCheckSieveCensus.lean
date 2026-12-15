import ZwsCheckSieveMiddle
import ZwsCheckSieveLarge

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {v K : ℝ} {P : Finset ℕ}

def genuine (n a b : ℕ) := (samples a b).filter (fun p => (n-p).Prime)

theorem genuine_sub (hw : Upper n a b) (hD : highCut n D < (n:ℝ)/3) :
    genuine n a b ⊆ sifted n (samples a b) (highSet n D) := by
  intro p hp
  obtain ⟨hs,ht⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hs,?_⟩
  intro q hq hq'
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hq
  have he : q = n-p := (Nat.dvd_prime ht).mp hq' |>.resolve_left hpr.ne_one
  have hc : (q:ℝ) ≤ highCut n D := (Nat.cast_le.mpr hle).trans
    (Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg n) D))
  have h3 : 3*q < n := by
    exact_mod_cast (show 3*(q:ℝ)<n by linarith)
  have h4 := (mem_Ioc.mp (mem_filter.mp hs).1).2
  have h5 := hw.2
  omega

theorem high_pointwise (hw : Upper n a b) (hD : highCut n D < (n:ℝ)/3) :
    Real.log n/2 * ((genuine n a b).card:ℝ) ≤ highSum n a b D := by
  unfold highSum sift
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (b:=∑ p ∈ genuine n a b, logWeight p) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg (genuine_sub hw hD)
      (fun p _ _ => Real.log_natCast_nonneg p))
  intro p hp
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨_,_,h3,_⟩ := hw.1.endpoint h1.le h2
  rw [logWeight]
  linarith [hw.1.high]

theorem high_count (hD : 1 ≤ D) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Upper n a b →
    ((genuine n a b).card:ℝ) ≤
      4 * model n a b (highSet n D) + K * (sigma n * n / Real.log n ^ 2) := by
  obtain ⟨K,hK,h⟩ := high_total hD
  refine ⟨K,hK,?_⟩
  filter_upwards [h, tiny_modulus D] with n hn ht
  intro he a b hw
  have ht' := (high_pointwise hw ht).trans (hn he hw.1)
  have hx : 0 < Real.log n := by linarith [hw.1.high]
  have hy : 1 ≤ sigma n := by rw [sigma_eq]; exact singularSeries_lower _
  have hp : K*n/Real.log n^2 ≤ Real.log n / 2 * (K*(sigma n * n / Real.log n^2)) := by
    rw [← mul_div_assoc,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hg : 1 ≤ Real.log n/2*sigma n := one_le_mul_of_one_le_of_one_le
      (by linarith [hw.1.high]) hy
    linarith only [mul_le_mul_of_nonneg_right hg
      (by positivity : (0:ℝ) ≤ K*n)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.log n / 2)
  rw [mul_add]
  have hs : Real.log n / 2 * (4 * model n a b (highSet n D)) =
      2 * expected a b * density (localMass n) (highSet n D) := by
    unfold model mainTerm
    field_simp
    norm_num
  rw [hs]
  exact ht'.trans (add_le_add_right hp _)

#print axioms genuine_sub
#print axioms high_pointwise
#print axioms high_count

end ZwsAudit.Sieve
end
