import ZwsCheckPrimeMarkLawJoint
import ZwsCheckPrimeMarkLawCompare

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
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

lemma zone_window (hn : 1 ≤ n) (hp : p ∈ centralZone n) :
    log n - 1 ≤ log p ∧ log p ≤ log n ∧
    log n - 1 ≤ log (n-p : ℕ) ∧ log (n-p : ℕ) ≤ log n := by
  obtain ⟨hs,hp1,hp2⟩ := zone_pair hp
  exact ⟨log_inner hn hp1,log_order hs,log_inner hn hp2,log_order (Nat.sub_le n _)⟩

lemma lower_window (ha : 0 < α) (hb : α < cutEdge) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ centralZone n,
      2 ≤ log p*unitFraction (lawMod n α) ∧ 2 ≤ log (n-p : ℕ)*unitFraction (lawMod n α) := by
  filter_upwards [eventually_ge_atTop 1,below_edge ha hb] with n hn hh p hp
  obtain ⟨h1,_,h2,_⟩ := zone_window hn hp
  have hf := (fraction_pos (law_pos n α)).le
  exact ⟨hh.le.trans (mul_le_mul_of_nonneg_right h1 hf),
    hh.le.trans (mul_le_mul_of_nonneg_right h2 hf)⟩

theorem law_interval (ha : 0 < α) (hb : α < cutEdge) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ p ∈ centralZone n, ∀ Z ∈ Set.Icc (0:ℝ) (sigma n),
      ∃ w : MarkLaw n (lawMod n α) (log p) (log (n-p : ℕ)),
        w.jointMass = Z ∧ (Z = 0 → w.avoids) := by
  filter_upwards [lower_window ha hb,sigma_enough ha] with n hh ht ev p hp z hz
  have hv := factor_pos ev (law_pos n α)
  have hc : z / pairFactor n (lawMod n α) ∈ Set.Icc (0:ℝ) 2 :=
    ⟨div_nonneg hz.1 hv.le,(div_le_iff₀ hv).mpr (hz.2.trans (ht ev))⟩
  obtain ⟨w,h1,h2⟩ := joint_variable n _ (hh p hp).1 (hh p hp).2 hc
  exact ⟨w,h1.trans (div_mul_cancel₀ _ hv.ne'),fun h => h2 (by rw [h,zero_div])⟩

#print axioms zone_window
#print axioms lower_window
#print axioms law_interval

end ZwsAudit.PrimeMark
end
