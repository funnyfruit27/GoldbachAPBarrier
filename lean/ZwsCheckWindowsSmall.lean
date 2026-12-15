import ZwsCheckWindowsPrice

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem logarithmic (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (log j)^6 ≤ δ/64 * log n ^ 2 →
      (breadth n j)^6 ≤ δ * log n ^ 2 := by
  filter_upwards [logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop (16^6 * 720 / δ))] with n hl hu j hj
  have hp : 0 < log n := by linarith
  have he := Real.pow_div_factorial_le_exp (log (log n)) (log_nonneg hl) 6
  rw [exp_log hp] at he
  norm_num [Nat.factorial] at he
  have hx := (div_le_iff₀ hd).mp hu
  have h1 := mul_le_mul_of_nonneg_right hx hp.le
  unfold breadth
  rcases le_total (max (16 * log (log n)) (2 * log j)) 1 with h|h
  · rw [max_eq_left h]
    linarith only [hl,h1]
  rw [max_eq_right h]
  rcases le_total (2 * log j) (16 * log (log n)) with hy|hy
  · rw [max_eq_left hy,mul_pow]
    linarith only [he,h1]
  rw [max_eq_right hy,mul_pow]
  linarith only [hj]

lemma scale_small (hn : 2 ≤ n) (hl : 1 ≤ log n) (ev : Even n)
    (hc : 0 < C) (he : 0 < ε) (hd : δ ≤ ε * mass / (32 * C))
    (ht : T ^ 6 ≤ δ * log n ^ 2) :
    C * scale n T ≤ ε * limitMass n := by
  have hl' : 0 < log n := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Quint.lower hn hl ev) he.le)
  have hx := ht.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  have ha : 0 < (n:ℝ) := by positivity
  rw [scale]
  field_simp at hx ⊢
  linarith only [hx]

theorem uniform (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ F : Tiles, lawful n F →
      breadth n F.card ^ 6 ≤ log n ^ 3 →
      variation n F ≤ C * scale n (breadth n F.card) := by
  obtain ⟨C,hC,h⟩ := aprime g
  refine ⟨constant C,constant_pos hC.le,?_⟩
  filter_upwards [eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 8)]
    with n hn hl F hf hu
  exact variation_bound ⟨hn,hl,hf⟩ ⟨hC,h⟩ hu

theorem precise (g : Global) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ F : Tiles, lawful n F →
      log (F.card:ℝ) ^ 6 ≤ δ * log n ^ 2 → variation n F ≤ ε * limitMass n := by
  obtain ⟨C,hC,h⟩ := uniform g
  let D := ε * mass / (32 * C)
  have hm := Sieve.positive_mass
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D/64,by positivity,?_⟩
  filter_upwards [h,logarithmic hd,eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop 1),
    logNatTop.eventually (eventually_ge_atTop D)] with n hv hu hn hl ho ev F hf hj
  have ht := hu _ hj
  have ht' : breadth n F.card ^ 6 ≤ log n ^ 3 :=
    ht.trans ((mul_le_mul_of_nonneg_right ho (sq_nonneg _)).trans_eq (by ring))
  exact (hv F hf ht').trans (scale_small hn hl ev hC he le_rfl ht)

#print axioms logarithmic
#print axioms scale_small
#print axioms uniform
#print axioms precise

end ZwsAudit.Windows
end
