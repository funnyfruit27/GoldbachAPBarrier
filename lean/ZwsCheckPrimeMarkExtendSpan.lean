import ZwsCheckPrimeMarkExtendTail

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

structure Span (Q K r q e d : ℕ) : Prop where
  lp : r = 1 ∨ r.Prime
  rp : q.Prime
  below : K < q
  small : r*K^2 ≤ Q
  left : 1 ≤ e ∧ r ∣ e ∧ ∃ u ∈ Icc 1 K, e ∣ r*u
  right : 1 ≤ d ∧ q ∣ d ∧ ∃ u ∈ Icc 1 K, d ∣ q*u

lemma Span.modulus (h : Span Q K r q e d) : 1 ≤ e.lcm d :=
  Nat.lcm_pos h.left.1 h.right.1

lemma Span.limits (h : Span Q K r q e d) : e ≤ Q ∧ 1 < d ∧ d ≤ q*K := by
  obtain ⟨u,hu,hd⟩ := h.left.2.2
  obtain ⟨v,hv,ht⟩ := h.right.2.2
  obtain ⟨hu1,hu2⟩ := mem_Icc.mp hu
  obtain ⟨hv1,hv2⟩ := mem_Icc.mp hv
  have hr : 0 < r := h.lp.elim (by omega) Nat.Prime.pos
  exact ⟨(Nat.le_of_dvd (Nat.mul_pos hr hu1) hd).trans ((Nat.mul_le_mul_left _
    (hu2.trans (by nlinarith))).trans h.small),h.rp.one_lt.trans_le
    (Nat.le_of_dvd h.right.1 h.right.2.1),
    (Nat.le_of_dvd (Nat.mul_pos h.rp.pos hv1) ht).trans (Nat.mul_le_mul_left _ hv2)⟩

lemma Span.accurate (h : Span Q K r q e d) (hx : Q ≤ X) (hB : B ≡ n [MOD d]) :
    |partialLocal B (e.lcm d) X - localMass B (e.lcm d)| ≤ spill n K r q := by
  obtain ⟨u,hu,hd⟩ := h.left.2.2
  obtain ⟨v,hv,ht⟩ := h.right.2.2
  obtain ⟨hu1,hu2⟩ := mem_Icc.mp hu
  obtain ⟨hv1,hv2⟩ := mem_Icc.mp hv
  have he : u*v ≤ K^2 := by rw [sq]; exact Nat.mul_le_mul hu2 hv2
  have hz := (Nat.mul_le_mul_left r he).trans (h.small.trans hx)
  have hh : 0 < r := h.lp.elim (by omega) Nat.Prime.pos
  by_cases ha : r=q
  · have hm : e.lcm d ∣ r*(u*v) := Nat.lcm_dvd
      (hd.trans (by rw [← mul_assoc];exact dvd_mul_right _ _))
      (ht.trans (by rw [ha,mul_comm u,← mul_assoc];exact dvd_mul_right _ _))
    have hl := (Nat.le_of_dvd (Nat.mul_pos hh (Nat.mul_pos hu1 hv1)) hm).trans hz
    rw [partialLocal,projection B h.modulus hl,sub_self,abs_zero]
    exact spill_nn _ _ _ _
  have hc : q.Coprime r := by
    rcases h.lp with hj|hj
    · simp [hj]
    exact (Nat.coprime_primes h.rp hj).mpr (Ne.symm ha)
  have hk : q.Coprime (r*(u*v)) := hc.mul_right
    ((h.rp.coprime_iff_not_dvd.mpr (fun hq =>
      (hu2.trans_lt h.below).not_ge (Nat.le_of_dvd hu1 hq))).mul_right
      (h.rp.coprime_iff_not_dvd.mpr (fun hq =>
      (hv2.trans_lt h.below).not_ge (Nat.le_of_dvd hv1 hq))))
  apply projection_tail h.lp h.rp (hB.of_dvd h.right.2.1) (Nat.mul_pos hu1 hv1) he hz hk
  · refine Nat.lcm_dvd (hd.trans ?_) (ht.trans ?_)
    · exact ⟨q*v,by ring⟩
    exact ⟨r*u,by ring⟩
  · exact Nat.le_of_dvd h.modulus (hc.symm.mul_dvd_of_dvd_of_dvd
      (h.left.2.1.trans (Nat.dvd_lcm_left ..)) (h.right.2.1.trans (Nat.dvd_lcm_right ..)))

#print axioms Span
#print axioms Span
#print axioms Span

end ZwsAudit.PrimeMark
end
