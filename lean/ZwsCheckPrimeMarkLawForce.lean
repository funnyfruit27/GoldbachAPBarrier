import ZwsCheckPrimeMarkLawEdge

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

theorem law_force (ha : cutEdge < α) (hb : α < 2*cutEdge)
    (hc : 0 < C) (hd : C < 2*lawScale α - lawScale α * lawScale α) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ p ∈ centralZone n,
      Nonempty (MarkLaw n (lawMod n α) (log p) (log (n-p:ℕ))) ∧
      ∀ w : MarkLaw n (lawMod n α) (log p) (log (n-p:ℕ)), C * sigma n < w.jointMass := by
  have hx := cut_edge_quarter.trans ha
  have hp : 0 < α := by linarith
  have h1 := scaled_unit_limit hp
  have h2 := (h1.const_mul 2).sub (h1.mul h1)
  have h3 := (law_exp_tends hp).const_mul C
  rw [mul_one] at h3
  obtain ⟨b,hcb,hbd⟩ := exists_between hd
  filter_upwards [eventually_ge_atTop 4096,power_ge hp 4,law_feasible hp hb,
    h3.eventually (gt_mem_nhds hcb),h2.eventually (lt_mem_nhds hbd)] with n hn hz hf h4 h5 ev p h
  have hh := lt_trans h4 h5
  obtain ⟨hu,hv⟩ := hf p h
  obtain ⟨w,hw⟩ := joint_exists ev hu hv
  refine ⟨⟨w⟩,?_⟩
  intro w'
  obtain ⟨_,hL,_,hT⟩ := zone_window (by omega) h
  have ht := (zone_info hn h).2.2.2.2
  have ht' := (fraction_pos (law_pos n α)).le
  have hv' := join_floor hu hv (mul_le_mul_of_nonneg_right hL ht')
    (mul_le_mul_of_nonneg_right hT ht')
  have hm := (w'.range (zero_lt_one.trans_le ht.1) (zero_lt_one.trans_le ht.2)).1
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sigma_compare (by omega) ev hz) hc.le) ?_
  rw [mul_left_comm, mul_comm]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hh.trans_le hv')
    (factor_pos ev (law_pos n α))) hm

#print axioms law_force

end ZwsAudit.PrimeMark
end
