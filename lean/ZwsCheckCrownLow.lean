import ZwsCheckCrownCount

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem lower_only (hp : 0 < p) (ha : beyond z p) (hd : 1 ≤ D) (hu : D ≤ z) :
    plain D p = log p := by
  have h1 := Nat.mem_divisors.mpr ⟨one_dvd p,hp.ne'⟩
  rw [plain,sum_eq_single_of_mem 1 h1]
  · simp [hd]
  intro d h hne
  have h0 := Nat.pos_of_mem_divisors h
  have hn := Nat.minFac_prime hne
  have hh := ha d.minFac hn (dvd_trans (Nat.minFac_dvd d) (Nat.dvd_of_mem_divisors h))
  have ht := Nat.minFac_le h0
  simp [show ¬d ≤ D by omega]

lemma log_high (hn : 2*log 4 ≤ log n) (h : node n i p) :
    log n / 2 ≤ log p := by
  linarith only [hn,(abs_le.mp h.gap).2]

theorem signal (hn : 2*log 4 ≤ log n) (hl : 0 < log n)
    (hp : p ∈ strong n i j) (hd : 1 ≤ D) (hu : D ≤ border n i) (c : Bool) :
    interaction n D c p < -(slopeAt i / 2 * log n ^ 2) := by
  obtain ⟨hv,hh⟩ := mem_filter.mp hp
  have ha := avoids hv
  have h1 : node n i (atSide c n p) := node_at (full n) (member hv) c
  have h2 : beyond (border n i) (atSide c n p) := by
    cases c
    · exact ha.2.2.1
    exact ha.2.2.2
  have h3 := log_high hn h1
  have h4 := slope_pos i
  rw [interaction,lower_only h1.1 h2 hd hu]
  refine (mul_lt_mul_of_pos_right hh (lt_of_lt_of_le (by positivity) h3)).trans_le ?_
  exact (mul_le_mul_of_nonpos_left h3 (neg_nonpos.mpr (by positivity :
    0 ≤ slopeAt i * log n))).trans_eq (by ring)

#print axioms lower_only
#print axioms signal

end ZwsAudit.Crown
end
