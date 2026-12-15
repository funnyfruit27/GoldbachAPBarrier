import ZwsCheckPrimeMarkMixedRows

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

def mixedRaw (n Q K q : ℕ) := toll n * mixedAdjusted n Q K q * (2 * log n)

lemma mixed_raw_nn (n Q K q : ℕ) : 0 ≤ mixedRaw n Q K q := by
  have := env_nn n
  have := mixed_adjusted_nn n Q K q
  have := log_nn n
  unfold mixedRaw toll
  positivity

lemma mixed_both (h : Ready n Q C T) (hw : Frame n a b) (hs : DivisorSpan n Q K r q e d)
    (he : 1 < e) : |rawSum n a b Q e d| ≤ mixedRaw n Q K q := by
  have hg := hs.modulus
  by_cases hv : ∃ t ∈ Ioc a b, e ∣ t ∧ d ∣ n-t
  · obtain ⟨t,ht,h1,h2⟩ := hv
    let B := t + e.lcm d * n
    have hb : n ≤ B := le_trans (Nat.le_mul_of_pos_left n hg) (Nat.le_add_left _ _)
    have hh : e.lcm d ∣ B-t := by rw [show B-t=e.lcm d * n by unfold B;omega];exact dvd_mul_right _ _
    have heB : e ∣ B := dvd_add h1 (dvd_mul_of_dvd_left (Nat.dvd_lcm_left _ _) n)
    have hdn : B ≡ n [MOD d] := by
      have hte : t ≡ B [MOD d] := (Nat.modEq_iff_dvd' (by unfold B;omega : t ≤ B)).mpr
        (dvd_trans (Nat.dvd_lcm_right _ _) hh)
      exact hte.symm.trans ((Nat.modEq_iff_dvd' ((mem_Ioc.mp ht).2.trans hw.ab.2.2)).mpr h2)
    have hnc : ¬B.Coprime (e.lcm d) := by
      intro hc
      have hu : e ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd heB (Nat.dvd_lcm_left _ _)
      exact he.not_ge (Nat.le_of_dvd (by decide) hu)
    have ht := mixed_profile h hw hs hb hdn
    simp only [localMass,ite_eq_right hnc,sub_zero] at ht
    have hn : 0 ≤ toll n * mixedAdjusted n Q K q :=
      mul_nonneg (mul_nonneg (by norm_num) (env_nn n)) (mixed_adjusted_nn ..)
    have hh' := descending n b hn ht
    have ht' := hh' b hw.sorted le_rfl
    refine (le_of_eq ?_).trans ht'
    exact congrArg abs (sum_congr rfl fun p hp => by
      simp only [baseValue,← mul_assoc,general_crt ((mem_Ioc.mp hp).2.trans hw.ab.2.2) hb heB hdn])
  have hu : rawSum n a b Q e d = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have hx : ¬(e ∣ p ∧ d ∣ n-p) := fun hx => hv ⟨p,hp,hx⟩
    unfold divides
    split_ifs <;> simp_all
  rw [hu,abs_zero]
  exact mixed_raw_nn _ _ _ _

lemma mixed_joint (h : Ready n Q C T) (hw : Piece n a b) (hs : DivisorSpan n Q K r q e d)
    (hh : q*K ≤ start n) (he : 1 < e) : |bothAt n a b Q e d| ≤ mixedRaw n Q K q := by
  refine (le_of_eq (congrArg abs ?_)).trans (mixed_both h (hw.frame h.big h.high) hs he)
  rw [bothAt,arena,sum_filter,rawSum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1,_⟩ := h.both_large hw hp
  by_cases hv : e ∣ p
  · by_cases hy : d ∣ n-p
    · rw [ite_eq_left (And.intro (drop_prime he hs.limits.1 h1 hv)
        (short_factor hw hp hs.limits.2.1 (hs.limits.2.2.trans hh) hy))]
    simp [divides,hy]
  simp [divides,hv]

def mixedFee (n Q K r q : ℕ) (C : ℝ) :=
  mixedRaw n Q K q + if r=1 then axisPrice n C else 0

lemma mixed_axis (h : Ready n Q C T) (hw : Piece n a b) (hs : DivisorSpan n Q K r q 1 d)
    (hh : q*K ≤ start n) :
    |bothAt n a b Q 1 d| ≤ mixedRaw n Q K q + axisPrice n C := by
  have hf := hw.frame h.big h.high
  have hd := hs.limits.2.2.trans hh
  rw [axis_eq h hw hs.limits.2.1 hd]
  have ht := mixed_profile h hf hs le_rfl (Nat.ModEq.refl n)
  have hx : Nat.lcm 1 d = d := Nat.dvd_antisymm (Nat.lcm_dvd (one_dvd _) dvd_rfl)
    (Nat.dvd_lcm_right ..)
  rw [hx] at ht
  have h4 : stable a b (fun p => divides d (n-p) * ZwsAudit.theta p - localMass n d)
      (C * apErr n) := by
    intro j ha hb
    simp only [prime_exact,first_rows ha]
    exact h.ap.2 hf j ha hb d hs.right.1 (hd.trans hw.left)
  have hu := ht.sub h4
  simp only [sub_sub_sub_cancel_right,← mul_sub] at hu
  have h0 : 0 ≤ toll n * mixedAdjusted n Q K q + C * apErr n := by
    have := mixed_adjusted_nn n Q K q
    have := h.ap.1
    have := log_nn n
    have := env_nn n
    unfold toll apErr
    positivity
  rw [mixedRaw,axisPrice,← add_mul]
  exact descending n b h0 hu b hw.sorted le_rfl

theorem mixed_entry (h : Ready n Q C T) (hw : Piece n a b) (hs : DivisorSpan n Q K r q e d)
    (hh : q*K ≤ start n) : |bothAt n a b Q e d| ≤ mixedFee n Q K r q C := by
  rw [mixedFee]
  rcases hs.left.1.eq_or_lt with he|he
  · subst e
    rw [ite_eq_left (Nat.eq_one_of_dvd_one hs.left.2)]
    exact mixed_axis h hw hs hh
  exact (mixed_joint h hw hs hh he).trans
    (le_add_of_nonneg_right (by split; exact axis_nn _ h.ap.1.le; exact le_rfl))

#print axioms mixed_raw_nn
#print axioms mixed_both
#print axioms mixed_joint
#print axioms mixed_axis
#print axioms mixed_entry

end ZwsAudit.PrimeMark
end
