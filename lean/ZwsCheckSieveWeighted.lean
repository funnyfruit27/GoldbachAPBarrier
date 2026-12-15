import ZwsCheckSieveSigned
import ZwsCheckSieveDensity

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {P : Finset ℕ}

theorem bias_ap (F : Finset ℕ) (n q : ℕ) (t : ℝ) :
    AP n F (bias n t) q = AP n F (fun _ => 1) q + t * AP n F (shifted n) q := by
  unfold AP bias
  rw [sum_add_distrib, mul_sum]

theorem bias_bound (H : SmallAP) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b →
    ∀ t : ℝ, |t| ≤ 1 → ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ Real.log n →
    |AP n (samples a b) (bias n t) q - mainTerm n a b * localMass n q| ≤ K * scale n := by
  obtain ⟨C,hC,h⟩ := signed_ap H
  obtain ⟨D,hD,hu⟩ := count_ap
  refine ⟨D+C,by positivity,?_⟩
  filter_upwards [h] with n hn
  intro he a b hw t ht q hq hx
  rw [bias_ap,add_sub_right_comm,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (hu hw q hq hx) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (hn he hw q hq hx)

def model (n a b : ℕ) (P : Finset ℕ) := mainTerm n a b * density (localMass n) P

theorem model_nonneg (hw : Window n a b) (he : Even n) (hp : ∀ p ∈ P, Nat.Prime p) :
    0 ≤ model n a b P :=
  mul_nonneg (main_nonneg hw) (prod_nonneg fun p ht =>
    sub_nonneg.mpr ((mass_bounds he (hp p ht)).2.1.trans (by norm_num)))

theorem scale_nonneg (n : ℕ) : 0 ≤ scale n :=
  div_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)

theorem weighted_screen (H : SmallAP) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b →
    ∀ m : ℕ, budget m ≤ 1/2 → ∀ x : ℝ, 0 < x → level x m ≤ Real.log n →
    ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ ltSum p ≤ x) → ∀ t : ℝ, |t| ≤ 1 →
    |sift n (samples a b) P (bias n t) - model n a b P| ≤
      2 * budget m * model n a b P + level x m * (K * scale n) := by
  obtain ⟨K,hK,h⟩ := bias_bound H
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with n hn
  intro he a b hw m hm x hx hlev P hp t ht
  exact sieve_fundamental m hm hx hp he (fun _ hs => bias_nonneg hw ht hs)
    (main_nonneg hw) (mul_nonneg hK.le (scale_nonneg n))
    (fun q hq hq' => hn he hw t ht q hq (hq'.trans hlev))

#print axioms bias_bound
#print axioms weighted_screen

end ZwsAudit.Sieve
end
