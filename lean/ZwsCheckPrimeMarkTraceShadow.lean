import ZwsCheckPrimeMarkTraceChoose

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

/-- The raw major-arc table does not include positivity, support, or integrality.
    All moduli and residue classes use the SAME signed sequence on the real interval. -/
def SignedFreedom (n : ℕ) (E : ℝ) :=
  ∀ Z : ℝ, |Z| ≤ (n:ℝ)*rootLog n → ∃ t : ℝ,
    TableAll n (distort n (balanceCut n) t) E ∧
    reflectedValue n (distort n (balanceCut n) t) = Z

lemma SignedFreedom.weaken (h : SignedFreedom n C) (he : C ≤ T) : SignedFreedom n T := by
  intro z hz
  obtain ⟨t,ht,hz⟩ := h z hz
  exact ⟨t,fun q hq r => (ht q hq r).trans he,hz⟩

theorem trace_shadow (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → SignedFreedom n (C*balanceScale n) := by
  obtain ⟨K,hK,hm⟩ := trace_mixed g
  obtain ⟨A,hA,ht⟩ := theta_all g
  refine ⟨34+32*(1+K)*(A+34),by positivity,?_⟩
  filter_upwards [hm,ht,align_eventually g,balance_eventually] with n hp hh ha hd ev z hz
  obtain ⟨t,ht',hv⟩ := trace_target hd (ha _ hd) hK.le (hp ev _ hd) hz
  exact ⟨t,fun q hq y => (distort_table hd.frame hd.pos hh t q hq y).trans
    (balance_tolerance hd hA.le ht'),hv⟩

lemma scale_little (he : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*balanceScale n ≤ ε * apErr n := by
  filter_upwards [rootLog_top.eventually (eventually_ge_atTop (C/ε)),
    logNatTop.eventually (eventually_ge_atTop 1)] with n hn hl
  have hh := (div_le_iff₀ he).mp hn
  rw [←scale_err hl,mul_left_comm ε]
  exact (mul_le_mul_of_nonneg_right hh (by unfold balanceScale rootLog;positivity)).trans_eq
    (by ring)

theorem trace_below_grh (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → SignedFreedom n (ε * apErr n) := by
  obtain ⟨C,_,ht⟩ := trace_shadow g
  filter_upwards [ht,scale_little he C] with n h hh ev
  exact (h ev).weaken hh

#print axioms SignedFreedom.weaken
#print axioms trace_shadow
#print axioms scale_little
#print axioms trace_below_grh

end ZwsAudit.PrimeMark
end
