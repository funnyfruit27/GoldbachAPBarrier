import ZwsCheckTwinsFactor

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def rate (n z m : ℕ) := 16 * sigma n * n / (m * log z ^ 2) + 10*(z:ℝ)^4

theorem half_window (hh : 1 ≤ h) (hz : 4 ≤ z) (hm : 1 ≤ m) (hr : beyond z m)
    (hU : U ⊆ path h m c) (hs : ∀ p ∈ U, beyond z p ∧ beyond z (2*h-p)) :
    (U.card:ℝ) ≤ rate (2*h) z m / 2 := by
  have hz1 : (1:ℝ) < z := by exact_mod_cast (by omega : 1 < z)
  have hu : 0 < selbergG (goldbachSieve h z) z := selbergG_pos hz1.le
  have hl := Real.log_pos hz1
  have ht := (line_survive hU hs).trans (sieve_budget hm hr (by omega) h c)
  refine ht.trans ?_
  have hp := mul_le_mul_of_nonneg_left (height hh hz) (Nat.cast_nonneg h)
  have hx : (h:ℝ)/m / selbergG (goldbachSieve h z) z ≤
      16 * sigma (2*h) * h / (m * log z ^ 2) := by
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m)]
  rw [rate,Nat.cast_mul,Nat.cast_ofNat]
  refine (add_le_add hx le_rfl).trans_eq ?_
  ring

#print axioms half_window

end ZwsAudit.Twins
end
