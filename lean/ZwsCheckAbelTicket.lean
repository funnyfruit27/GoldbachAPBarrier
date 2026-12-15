import ZwsCheckAbelSaving

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma at_prime (ha : 1 ≤ a) (hu : a*X ≤ n) (hp : p ∈ Nat.primesLE X) :
    a*p ∈ Icc 1 n ∧ X/p ∈ Icc 1 n := by
  obtain ⟨hh,ht⟩ := Nat.mem_primesLE.mp hp
  have hx : X ≤ n := (Nat.le_mul_of_pos_left _ ha).trans hu
  exact ⟨mem_Icc.mpr ⟨Nat.mul_pos ha ht.pos,(Nat.mul_le_mul_left _ hh).trans hu⟩,
    mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le ht.pos).mpr (by simpa using hh),
      (Nat.div_le_self X p).trans hx⟩⟩

theorem average :
    ∃ C : ℝ, 0 < C ∧ ∀ {z n a X : ℕ}, Room z n → 1 ≤ a → a*X ≤ n →
      ∑ p ∈ Nat.primesLE X, primeWeight p * sm (Crown.screen z*a*p) (X/p)^2 ≤
        C * log z := by
  obtain ⟨K,hK,h⟩ := log_saving
  have ht := toll_pos
  refine ⟨(K+2*(2*toll+2))^2,by positivity,?_⟩
  intro z n a X r ha hu
  refine telescoping r.pos (Nat.primesLE X) primeWeight
    (fun p => sm (Crown.screen z*a*p) (X/p)) (fun p _ => wt_nn p) ?_
  intro p hp
  obtain ⟨h1,h2⟩ := at_prime ha hu hp
  have h3 := h r h1 h2
  rw [← mul_assoc (Crown.screen z)] at h3
  have h4 := mul_le_mul_of_nonneg_right (ticket_log hp)
    (abs_nonneg (sm (Crown.screen z*a*p) (X/p)))
  have h5 := mul_le_mul_of_nonneg_left (sm_basic (Crown.screen z*a*p) (X/p))
    (by positivity : 0 ≤ 2*toll+2)
  have h6 := le_mul_of_one_le_right (by positivity : 0 ≤ 2*(2*toll+2)) r.one
  linarith only [h3,h4,h5,h6]

#print axioms at_prime
#print axioms average

end ZwsAudit.Abel
end
