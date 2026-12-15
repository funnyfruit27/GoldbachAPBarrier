import ZwsCheckTwinsMean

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

def peak (n p : ℕ) := max (num p) (num (n-p))

lemma flip (h : both n z p) : both n z (n-p) := by
  have h1 := h.1
  have h2 := h.2.1
  refine ⟨by omega,by omega,h.2.2.2,?_⟩
  rw [Nat.sub_sub_self h2.le]
  exact h.2.2.1

lemma both_sum (hg : ∀ p ∈ U, both n z p) (f : ℕ → ℝ) :
    ∑ p ∈ U, f (n-p) = ∑ q ∈ U.image (fun p => n-p), f q := by
  symm
  refine sum_image ?_
  intro p hp q hq he
  have h1 := (hg p hp).2.1
  have h2 := (hg q hq).2.1
  change n-p = n-q at he
  omega

theorem peak_power (b : ℕ) (hb : 1 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n z : ℕ}, 2 ≤ n → Even n → 4 ≤ z → z^12 ≤ n →
      ∀ U : Finset ℕ, (∀ p ∈ U, both n z p) →
      ∑ p ∈ U, (b:ℝ)^peak n p ≤ K * scale n z * (log n / log z) ^ (b^2) := by
  obtain ⟨K,hK,hu⟩ := power_rough b hb
  refine ⟨2*K,by positivity,?_⟩
  intro n z hn ev hz hy U hg
  have h1 := hu hn ev hz hy U hg
  have h2 := hu hn ev hz hy (U.image (fun p => n-p)) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact flip (hg p hp))
  rw [← both_sum hg (fun p => (b:ℝ)^num p)] at h2
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring :
      K * scale n z * (log n / log z) ^ (b^2) + K * scale n z * (log n / log z) ^ (b^2) =
      2*K * scale n z * (log n / log z) ^ (b^2)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [peak]
  rcases le_total (num p) (num (n-p)) with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (by positivity)

#print axioms flip
#print axioms both_sum
#print axioms peak_power

end ZwsAudit.Twins
end
