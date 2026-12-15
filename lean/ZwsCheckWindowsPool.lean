import ZwsCheckWindowsSmall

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

def total (n : ℕ) (F : Tiles) :=
  ∑ w ∈ F, |recoveryValue n w.1 w.2|

def debt (n : ℕ) (F : Tiles) :=
  ∑ w ∈ F, max 0 (-recoveryValue n w.1 w.2)

lemma pair_nonnegative (n a b : ℕ) : 0 ≤ exactPairs n a b := by
  rw [half_character]
  exact sum_nonneg fun _ _ => pair_nn _ _

lemma neg_le (n : ℕ) (F : Tiles) : debt n F ≤ variation n F := by
  refine sum_le_sum fun w _ => max_le (abs_nonneg _) ?_
  exact le_trans (by rw [difference]; linarith only [pair_nonnegative n w.1 w.2])
    (le_abs_self (difference n w))

lemma total_upper (hn : 1 ≤ n) {F : Tiles} (hf : lawful n F) :
    total n F ≤ n * centralMass n + variation n F := by
  refine le_trans ?_ (add_le_add (joint_pairs hn hf) (le_refl (variation n F)))
  rw [variation,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have hx := pair_nonnegative n w.1 w.2
  have hh := abs_le.mp (le_refl |difference n w|)
  unfold difference at *
  exact abs_le.mpr ⟨by linarith only [hx,hh.2],by linarith only [hh.1]⟩

theorem under_miss (g : Global) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ F : Tiles, lawful n F →
      log (F.card:ℝ) ^ 6 ≤ δ * log n ^ 2 →
      debt n F ≤ ε * limitMass n ∧
      (centralMass n ≤ ZwsAudit.threshold n → total n F ≤ (1+ε) * limitMass n) := by
  obtain ⟨δ,hδ,h⟩ := precise g he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hv hn ev F hf hj
  have hb := hv ev F hf hj
  refine ⟨(neg_le n F).trans hb,fun hm => ?_⟩
  have ht : (n:ℝ) * centralMass n ≤ limitMass n := mul_le_mul_of_nonneg_left hm (by positivity)
  rw [add_mul,one_mul]
  exact (total_upper hn hf).trans (add_le_add ht hb)

#print axioms neg_le
#print axioms total_upper
#print axioms under_miss

end ZwsAudit.Windows
end
