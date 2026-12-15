import ZwsCheckTwinsSteps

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

def depthAt (i : ℕ) := (i+2)*1027

def Controlled (K : ℝ) :=
  ∀ {n i : ℕ}, 4096 ≤ n → 1 ≤ log n → Even n → 4 ≤ i → 4 ≤ cut n (i+1) →
    ∀ U : Finset ℕ, (∀ p ∈ U, both n (cut n (i+1)) p) →
      (∀ p ∈ U, depthAt i ≤ peak n p) →
       ∑ p ∈ U, largeFee n p ≤ K * capacityAt n / (2:ℝ)^(i+2)

theorem controlled : ∃ K : ℝ, 0 < K ∧ Controlled K := by
  obtain ⟨K,hK,hu⟩ := weighted_tail
  refine ⟨K,hK,?_⟩
  intro n i hn hl ev hi hz U hg ht
  have hs := hu hn hl ev hz (mature (by omega) hz) U hg ht
  have hc := capacity_nonneg (by omega : 2 ≤ n) ev
  have hr := log_ratio (by omega : 1 ≤ n) hz
  have he := pow_le_pow_left₀ (div_nonneg (log_nn _) (log_nn _)) hr 1026
  have hh := hs.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hK.le hc))
  have hd : (2:ℝ)^depthAt i = (2:ℝ)^(i+2) * ((2:ℝ)^(i+2))^1026 := by
    rw [← pow_mul,← pow_add,depthAt]
    congr 1
    omega
  rw [hd] at hh
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((2:ℝ)^(i+2))^1026)
  rw [mul_assoc,mul_comm (∑ p ∈ U, largeFee n p)]
  exact hh

#print axioms controlled

end ZwsAudit.Twins
end
