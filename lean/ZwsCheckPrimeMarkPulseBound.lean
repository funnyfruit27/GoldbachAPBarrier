import ZwsCheckPrimeMarkPulseProduct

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

lemma pulse_near (he : 0 < ε)
    (h : |Sieve.density (localMass n) U - 1/2| < min (1/8) (ε/8)) (t : ℕ) :
    |pulse n U t| ≤ 1+ε ∧ (Sieve.survives U t → pulse n U t = 1) := by
  obtain ⟨hx,hy⟩ := lt_min_iff.mp h
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have hr := (abs_lt.mp hy).2
  have h0 : 0 < Sieve.density (localMass n) U := by linarith
  have h1 : 0 < 1-Sieve.density (localMass n) U := by linarith
  rw [pulse,Sieve.mass_flag]
  split
  · rw [div_self h1.ne',abs_one]
    exact ⟨by linarith,fun _ => rfl⟩
  next hh =>
    rw [zero_sub,abs_div,abs_neg,abs_of_pos h0,abs_of_pos h1,div_le_iff₀ h1]
    refine ⟨?_,fun h => (hh h).elim⟩
    linarith only [hr,mul_le_mul_of_nonneg_left
      (by linarith : 1/4 ≤ 1-Sieve.density (localMass n) U) he.le]

lemma wave_bound (ha : 0 < α) (m : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ t, |waveSign n α m t| ≤ 1+ε ∧
      (Sieve.survives (lawMod n α).primeFactors t → waveSign n α m t = 1) := by
  induction m generalizing ε with
  | zero =>
    exact Eventually.of_forall fun _ _ t => by simp [waveSign,he.le]
  | succ m ih =>
    let δ := min 1 (ε/3)
    have hd : 0 < δ := by unfold δ;positivity
    filter_upwards [eventually_ge_atTop 1,ih hd,
      tiltBand_limit (layer_pos ha m) (by positivity : 0 < min (1/8) (δ/8))]
      with n hn h1 h2 ev t
    obtain ⟨hk,hv⟩ := h1 ev t
    obtain ⟨hg,hc⟩ := pulse_near hd (h2 ev) t
    rw [waveSign,prod_range_succ]
    change |waveSign n α m t * pulse n (pulseBand n α m) t| ≤ _ ∧ _
    refine ⟨?_,?_⟩
    · rw [abs_mul]
      refine (mul_le_mul hk hg (abs_nonneg _) (by positivity)).trans ?_
      have ht : δ ≤ 1 := min_le_left _ _
      have hh : δ ≤ ε/3 := min_le_right _ _
      nlinarith only [hh,mul_le_mul_of_nonneg_right ht hd.le]
    intro h
    exact (congrArg₂ (· * ·) (hv h) (hc (fun q hq => h q (pulseBand_sub hn ha m hq)))).trans
      (one_mul _)

#print axioms pulse_near
#print axioms wave_bound

end ZwsAudit.PrimeMark
end
