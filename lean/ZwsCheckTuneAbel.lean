import ZwsCheckTuneTune

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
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
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {f g : ℕ → ℝ}

lemma ascending (hb : b ≤ n) : partialLog n b id := by
  intro a D f hd h j ha hu
  let W (i : ℕ) := max 0 (log n - log i)
  have ht : Antitone W :=
    fun _ _ hi => max_le_max le_rfl (sub_le_sub_left (log_order hi) _)
  have hn (i : ℕ) : 0 ≤ W i := le_max_left ..
  have hv (i : ℕ) : W i ≤ log n := max_le (log_nn _) (sub_le_self _ (log_nn _))
  have h1 : |∑ p ∈ Ioc a j, f p * W p| ≤ D * log n :=
    (Quint.abel ha ht hn (fun k h1 h2 => h k h1 (h2.trans hu))).trans
      (mul_le_mul_of_nonneg_left (hv _) hd)
  have h2 : (∑ p ∈ Ioc a j, f p * log p) =
      (∑ p ∈ Ioc a j, f p) * log n - ∑ p ∈ Ioc a j, f p * W p := by
    rw [sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hy : log p ≤ log n := log_order ((mem_Ioc.mp hp).2.trans (hu.trans hb))
    rw [show W p = log n - log p from max_eq_right (sub_nonneg.mpr hy)]
    ring
  change |∑ p ∈ Ioc a j, f p * log p| ≤ _
  rw [h2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (log_nn n)]
  have h3 := mul_le_mul_of_nonneg_right (h j ha hu) (log_nn n)
  linarith only [h1,h3]

lemma stable.shift {u : ℕ → ℕ} (hu : partialLog n b u)
    (h : stable a b f C) (hc : 0 ≤ C) (hn : 1 ≤ n) (hl : Q ≤ n) :
    stable a b (fun i => f i * (log (u i) - levelSum Q)) (3 * envelope n * C) := by
  intro j ha hb
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (level_nn _)]
  have h1 := hu hc h j ha hb
  have h2 := mul_le_mul (h j ha hb) (level_upper hn hl) (level_nn _) hc
  have h3 := mul_le_mul_of_nonneg_left (env_big n) hc
  linarith only [h1,h2,h3,hc]

lemma stable.interpolate {u : ℕ → ℕ} (hu : partialLog n b u)
    (hf : stable a b f C) (hg : stable a b g C) (hc : 0 ≤ C) (hn : 1 ≤ n)
    (hq : 1 ≤ Q) (hl : Q ≤ n) :
    stable a b (fun i => blend Q (u i) (f i) (g i)) (49 * envelope n * C) := by
  have ht : 0 < gap Q := lt_of_lt_of_le (by norm_num) (gap_lower hq)
  intro j ha hb
  have h1 := (hg.sub hf).shift hu (by positivity) hn hl j ha hb
  have h2 := hf j ha hb
  have he := env_nn n
  have h3 : 1 ≤ envelope n := (le_add_of_nonneg_right (log_nn n)).trans (env_big n)
  have h4 := mul_le_mul_of_nonneg_right h3 hc
  simp only [blend,← mul_div_assoc,sum_add_distrib,← sum_div]
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_of_pos ht]
  have h5 := div_le_div₀ (by positivity) h1 (by norm_num : 0 < (1:ℝ)/8) (gap_lower hq)
  linarith only [h2,h4,h5]

#print axioms ascending
#print axioms stable.shift
#print axioms stable.interpolate

end ZwsAudit.Tune
end
