import ZwsCheckTuneDense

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

def signalTotal (n Q : ℕ) (F : Tiles) :=
  ∑ w ∈ F, |opportunity n w.1 w.2 + composites n w.1 w.2 Q|

lemma total_upper (Q : ℕ) (hn : 1 ≤ n) {F : Tiles} (hf : lawful n F) :
    signalTotal n Q F ≤ n * centralMass n + deviation n Q F := by
  refine le_trans ?_ (add_le_add (joint_pairs hn hf) (le_refl (deviation n Q F)))
  rw [deviation,← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  have hx := Windows.pair_nonnegative n w.1 w.2
  change |signed n w.1 w.2 Q| ≤ _
  have hh := abs_le.mp (le_refl |exactPairs n w.1 w.2 - signed n w.1 w.2 Q|)
  exact abs_le.mpr ⟨by linarith only [hx,hh.2],by linarith only [hh.1]⟩

theorem under_miss (g : Global) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      ∀ j : ℕ, 1 ≤ j → (j:ℝ) ≤ (n:ℝ)^(1/2-δ:ℝ) → ∀ F : Tiles, lawful n F →
        F.card ≤ j → signalTotal n (optimum n j) F ≤ (1+ε) * limitMass n := by
  filter_upwards [precise g hd he,eventually_ge_atTop 1] with n hv hn ev hm j hj hu F hf hk
  have h1 : (n:ℝ) * centralMass n ≤ limitMass n := mul_le_mul_of_nonneg_left hm (by positivity)
  rw [add_mul,one_mul]
  exact (total_upper _ hn hf).trans (add_le_add h1 (hv ev j hj hu F hf hk))

theorem forced (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      ∀ a b, Piece n a b →
      - (n:ℝ)^(3/4+ε:ℝ) ≤ signed n a b (standard n) ∧
       signed n a b (standard n) ≤ limitMass n + (n:ℝ)^(3/4+ε:ℝ) := by
  filter_upwards [individual g he,eventually_ge_atTop 1] with n hv hn ev hm a b hw
  have h1 := abs_le.mp (hv ev a b hw)
  have h2 : exactPairs n a b ≤ limitMass n :=
    (one_piece hn hw).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  constructor
  · linarith only [h1.2,Windows.pair_nonnegative n a b]
  linarith only [h1.1,h2]

#print axioms total_upper
#print axioms under_miss
#print axioms forced

end ZwsAudit.Tune
end
