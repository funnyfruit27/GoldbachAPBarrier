import ZwsCheckPrimeMarkVeilChoice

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

def levelTests (n : ℕ) (β : ℝ) (d : ℕ) := d ≤ powerAt n β

lemma level_dvd (hn : 1 ≤ n) (h : β ≤ α) (hd : 1 ≤ d) (hc : levelTests n β d) :
    d ∣ lawMod n α :=
  dvd_at hd (hc.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : (1:ℝ) ≤ (n:ℝ)) h)))

theorem sift_all (hb : 0 ≤ β) (ha : β < α) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∀ L T : ℝ, L*unitFraction (lawMod n α) ∈ Set.Icc (1:ℝ) (10/9) →
        T*unitFraction (lawMod n α) ∈ Set.Icc (1:ℝ) (10/9) →
        sigma n ≤ 160/159*pairFactor n (lawMod n α) →
        CanSift n (lawMod n α) L T (levelTests n β) := by
  have hp := hb.trans_lt ha
  obtain ⟨θ,ht,hv,m,hm⟩ := ring_choice hb ha
  have hv' : θ < 1 := by linarith
  filter_upwards [ring_ready hp ht hv m,eventually_ge_atTop 2] with n h hn ev L T hl hr h0
  have hn' : 1 ≤ n := by omega
  have hh : BandData n α θ m := ⟨hn',hp,ht,hv',h ev⟩
  exact choose_sift hh ev (power_one hn' hb : levelTests n β 1)
    (fun _ hd hc => shelf_all hn hp ht hv' hm hd hc) hl hr h0

/-- Identical tests through the square root on both one-sided marks.
    The conclusion changes when raw uniformity is imposed only at the tested moduli. -/
theorem sqrt_split :
    ∀ᶠ n : ℕ in atTop, Even n →
      (∀ d ∈ Icc 1 (powerAt n (1/2)), d ∣ lawMod n guardIndex) ∧
      ∀ p ∈ centralZone n, UniformForced n (lawMod n guardIndex) (log p) (log (n-p:ℕ)) ∧
        CanSift n (lawMod n guardIndex) (log p) (log (n-p:ℕ)) (sqrtTests n) := by
  have h : 1/2 < guardIndex := by norm_num [guardIndex]
  filter_upwards [sift_all (by norm_num) h,guard_zone,guard_main,eventually_ge_atTop 1]
    with n hh hz hg hn ev
  refine ⟨fun d hd => level_dvd hn h.le (mem_Icc.mp hd).1 (mem_Icc.mp hd).2,?_⟩
  intro p hp
  obtain ⟨h0,h1⟩ := hz ev
  obtain ⟨hl,ht⟩ := h1 p hp
  exact ⟨hg ev p hp,hh ev _ _ ⟨(guard_inv hl).1,hl.2⟩ ⟨(guard_inv ht).1,ht.2⟩ h0⟩

#print axioms level_dvd
#print axioms sift_all
#print axioms sqrt_split

end ZwsAudit.PrimeMark
end
