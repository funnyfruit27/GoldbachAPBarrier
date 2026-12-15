import ZwsCheckPrimeMarkVeilOrth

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

variable [NeZero M] {v₀ f : ZMod M → ℝ}

theorem SpotWitness.minor (h : SpotWitness n M Q v₀) (hc : 0 ≤ C) (hf : Solo n M Q f)
    (hb : ∀ x, f x ≤ pairSignal n C x) : (∑ x, f x) ≤ 0 := by
  have hh := h.best hc hf
  simp only [sub_zero,abs_of_nonneg (pairSignal_pos n hc _),
    abs_of_nonneg (sub_nonneg.mpr (hb _)),sum_sub_distrib] at hh
  linarith

theorem SpotWitness.major (h : SpotWitness n M Q v₀) (hc : 0 ≤ C) (hf : Solo n M Q f)
    (hb : ∀ x, pairSignal n C x ≤ f x) :
    2*(∑ x : ZMod M, pairSignal n C x) ≤ ∑ x, f x := by
  have hh := h.best hc hf
  simp only [sub_zero,abs_of_nonneg (pairSignal_pos n hc _),
    abs_of_nonpos (sub_nonpos.mpr (hb _)),neg_sub,sum_sub_distrib] at hh
  linarith

lemma pair_actual {p : ℕ} (hp : IsUnit (p:ZMod M) ↔ p.Prime)
    (hy : IsUnit ((n:ZMod M)-(p:ZMod M)) ↔ (n-p).Prime) :
    pairSignal n (log p * log (n-p:ℕ)) (p:ZMod M) = ZwsAudit.theta p * ZwsAudit.theta (n-p) := by
  simp only [pairSignal,doubleSpot,unitFlag,hp,hy,ZwsAudit.theta]
  split_ifs <;> ring

/-- The comparison is on a full residue system. The last equality identifies its
    target on the actual integers, without replacing an interval by that system. -/
theorem full_barrier (hb : 0 ≤ β) (hu : β < 1) :
    ∃ α, 1/2 ≤ α ∧ β < α ∧ α < 1 ∧
      ∀ᶠ n : ℕ in atTop, Even n →
        (∀ d ∈ Icc 1 (powerAt n β), d ∣ lawMod n α) ∧
        (∃ W : ZMod (lawMod n α) → ℝ, SpotWitness n (lawMod n α) (powerAt n β) W) ∧
        ∀ p ∈ central n, pairSignal n (log p * log (n-p:ℕ)) (p:ZMod (lawMod n α)) =
          ZwsAudit.theta p * ZwsAudit.theta (n-p) := by
  obtain ⟨α,ha,ht⟩ := exists_between (max_lt (by norm_num : (1:ℝ)/2 < 1) hu)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp ha
  refine ⟨α,h1.le,h2,ht,?_⟩
  filter_upwards [dual_all hb h2,integer_marks h1.le ht,eventually_ge_atTop 1]
    with n hw hi hn ev
  exact ⟨fun _ hd => level_dvd hn h2.le (mem_Icc.mp hd).1 (mem_Icc.mp hd).2,hw ev,
    fun p hp => pair_actual (hi p hp).1 (hi p hp).2.1⟩

#print axioms SpotWitness.minor
#print axioms SpotWitness.major
#print axioms pair_actual
#print axioms full_barrier

end ZwsAudit.PrimeMark
end
