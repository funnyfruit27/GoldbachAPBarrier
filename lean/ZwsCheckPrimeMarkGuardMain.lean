import ZwsCheckPrimeMarkGuardIndex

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

def UniformForced (n M : ℕ) [NeZero M] (L T : ℝ) :=
  Nonempty (ShortLaw n M L T (sqrtTests n)) ∧
    ∀ w : ShortLaw n M L T (sqrtTests n), sigma n/6 < w.jointMass

lemma guard_inv (h : C ∈ Set.Icc (160/159:ℝ) (10/9)) :
    1 ≤ C ∧ 9/10 ≤ C⁻¹ ∧ C⁻¹ ≤ 159/160 := by
  have hl : 1 ≤ C := by linarith only [h.1]
  have hp := zero_lt_one.trans_le hl
  exact ⟨hl,by rw [←one_div,le_div_iff₀ hp];linarith only [h.2],
    (inv_le_iff_one_le_mul₀ hp).2 (by linarith only [h.1])⟩

/-- Uniform *joint* raw residues plus exact, short prime marginals force a positive joint mark.
    No GRH is required in this finite comparison. -/
theorem guard_main :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ p ∈ centralZone n,
      UniformForced n (lawMod n guardIndex) (log p) (log (n-p:ℕ)) := by
  have ha : 0 < guardIndex := by norm_num [guardIndex]
  have h1 : 1/4 < (1/4)*lawScale guardIndex := by linarith only [guard_scale.1]
  filter_upwards [guard_zone,guard_save ha (by norm_num) (by norm_num [guardIndex]) h1,
    eventually_ge_atTop 1] with n hZ hG hn ev p hp
  obtain ⟨hA,hB⟩ := hZ ev
  obtain ⟨hl,ht⟩ := hB p hp
  obtain ⟨hL,hL',_⟩ := guard_inv hl
  obtain ⟨hT,hT',_⟩ := guard_inv ht
  obtain ⟨w₀,_⟩ := joint_exists ev hL hT
  refine ⟨⟨w₀.short _⟩,fun w => ?_⟩
  have he : ∀ d : ℕ, 1 ≤ d → d ≤ powerAt n (1/4)*powerAt n (1/4) → sqrtTests n d :=
    fun _ _ hd => hd.trans (guard_square hn)
  have hg := hG ev
  rw [guardSave_eq ev] at hg
  have hh := factor_pos ev (law_pos n guardIndex)
  apply lt_of_lt_of_le _ (guard_strength ev (power_one hn (by norm_num)) he w hL hT
    (by norm_num : (0:ℝ) ≤ 1/5) ?_)
  · linarith only [hA,hh]
  linarith only [hL',hT',hg]

#print axioms guard_inv
#print axioms guard_main

end ZwsAudit.PrimeMark
end
