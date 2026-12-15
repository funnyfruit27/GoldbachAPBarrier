import ZwsCheckWindowsImprove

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

def signedGap (n : ℕ) (w : ℕ × ℕ) :=
  Quint.model n w.1 w.2 + Quint.model n (reverseCut n w.2) (reverseCut n w.1) +
  addUp n w.1 w.2 reserve + addUp n w.1 w.2 Coupled.tail -
  (flatDouble n w.1 w.2 + addUp n w.1 w.2 Coupled.cost)

lemma signed_eq (hw : Frame n a b) :
    signedGap n (a,b) = recoveryValue n a b := by
  rw [signedGap,recoveryValue,mainValue,decompose hw]
  dsimp only
  ring

lemma tilted_windows (n : ℕ) (F : Tiles) (u : ℕ × ℕ → ℝ) (hu : ∀ w ∈ F, |u w| ≤ 1) :
    |∑ w ∈ F, u w * difference n w| ≤ variation n F := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun w hw => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu w hw)

theorem gap_control (g : Global) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ F : Tiles, lawful n F →
      log (F.card:ℝ) ^ 6 ≤ δ * log n ^ 2 →
      (∀ u : ℕ × ℕ → ℝ, (∀ w ∈ F, |u w| ≤ 1) →
        |∑ w ∈ F, u w * (exactPairs n w.1 w.2 - signedGap n w)| ≤ ε * limitMass n) ∧
      (centralMass n ≤ ZwsAudit.threshold n →
        ∑ w ∈ F, |signedGap n w| ≤ (1+ε) * limitMass n) := by
  obtain ⟨δ,hδ,h⟩ := precise g he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 8)]
    with n hv hn hl ev F hf hj
  have hx (w) (hw : w ∈ F) : signedGap n w = recoveryValue n w.1 w.2 :=
    signed_eq ((hf.1 w hw).frame hn hl)
  have hb := hv ev F hf hj
  constructor
  · intro u hu
    refine le_trans (le_of_eq ?_) ((tilted_windows n F u hu).trans hb)
    exact congrArg abs (sum_congr rfl fun w hw => by rw [hx w hw,difference])
  intro hm
  have ht : (n:ℝ) * centralMass n ≤ limitMass n := mul_le_mul_of_nonneg_left hm (by positivity)
  rw [add_mul,one_mul]
  refine le_trans (le_of_eq ?_) ((total_upper (by omega) hf).trans (add_le_add ht hb))
  exact sum_congr rfl fun w hw => congrArg abs (hx w hw)

#print axioms signed_eq
#print axioms tilted_windows
#print axioms gap_control

end ZwsAudit.Windows
end
