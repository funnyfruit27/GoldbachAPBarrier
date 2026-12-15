import ZwsCheckMarkedScale

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma bulk {t v : ℕ → ℝ} (hl : ∑ p ∈ U, t p ^ 2 ≤ n * envelope n ^ 64)
    (hr : ∑ p ∈ U, v p ^ 2 ≤ n * (price n (heavy M Q) * envelope n ^ 2)) :
    (66 * envelope n ^ 4 * (∑ p ∈ U, t p * v p))^2 ≤ (n:ℝ)^2 * penalty n Q M := by
  have h1 := (sum_mul_sq_le_sq_mul_sq U t v).trans
    (mul_le_mul hl hr (by positivity) (by positivity))
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by unfold penalty;ring)

lemma left_error (hn : 1 ≤ n) (hu : U ⊆ Ioo 0 n) (M Q : ℕ) :
    (66 * envelope n ^ 4 * (∑ p ∈ U, tau p * debris M Q p))^2 ≤
      (n:ℝ)^2 * penalty n Q M := by
  have hs : U ⊆ Icc 1 n := fun p hp =>
    mem_Icc.mpr ⟨(mem_Ioo.mp (hu hp)).1,(mem_Ioo.mp (hu hp)).2.le⟩
  have hh := (square_tau hn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (env_one n) (by decide : 4 ≤ 64)) (Nat.cast_nonneg n))
  exact bulk ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans hh)
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans (debris_total hn M Q))

lemma right_error (hn : 1 ≤ n) (hu : U ⊆ Ioo 0 n) (M Q : ℕ) :
    (66 * envelope n ^ 4 * (∑ p ∈ U, tau p ^ 3 * debris M Q (n-p)))^2 ≤
      (n:ℝ)^2 * penalty n Q M := by
  have hh : ∑ p ∈ U, (tau p ^ 3)^2 ≤ n * envelope n ^ 64 := by
    simp only [← pow_mul]
    exact moment_bound hn hu 6
  exact bulk hh ((reflect_mean hu (debris M Q)).trans (debris_total hn M Q))

theorem discard :
    ∀ᶠ n : ℕ in atTop, ∀ Q C T, Ready n Q C T → ∀ z α, ScaleFits n z α →
      ∀ j, slack n Q (2*j+91) α → ∀ U V, tiny z U → tiny z V →
      ∀ f, admissible f → ∀ a b, Piece n a b →
      |valued n a b Q (modulus U) (modulus V) f -
        approximation n a b Q (modulus U) (modulus V) f| ≤ 2 * allowance n j := by
  filter_upwards [higher_cost] with n h Q C T hw z α hs j ht U V hu hv f hf a b hb
  have hh := contained hw hb
  have hl : 1 < log n := lt_of_lt_of_le (by norm_num) hw.high
  rw [two_mul]
  exact (two_errors hf hw hb _ _).trans (add_le_add
    (tail_pay hl hw.startQ ht (left_error hw.pos hh _ _) (h z α hs U hu _))
    (tail_pay hl hw.startQ ht (right_error hw.pos hh _ _) (h z α hs V hv _)))

#print axioms left_error
#print axioms right_error
#print axioms discard

end ZwsAudit.Marked
end
