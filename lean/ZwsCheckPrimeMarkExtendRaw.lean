import ZwsCheckPrimeMarkExtendCount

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

def rawPrice (n Q K r q : ℕ) := toll n * adjusted n Q K r q * (2 * log n)

lemma raw_price_nn (n Q K r q : ℕ) : 0 ≤ rawPrice n Q K r q := by
  have := env_nn n
  have := adjusted_nn n Q K r q
  have := log_nn n
  unfold rawPrice toll
  positivity

lemma raw_large (h : Ready n Q C T) (hw : Frame n a b) (hs : Span Q K r q e d)
    (he : 1 < e) : |rawSum n a b Q e d| ≤ rawPrice n Q K r q := by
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
    have ht := counted_profile h hw hs hb hdn
    simp only [localMass,ite_eq_right hnc,sub_zero] at ht
    have hn : 0 ≤ toll n * adjusted n Q K r q :=
      mul_nonneg (mul_nonneg (by norm_num) (env_nn n)) (adjusted_nn ..)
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
  exact raw_price_nn _ _ _ _ _

lemma short_factor (hw : Piece n a b) (hp : p ∈ Ioc a b) (hd : 1 < d)
    (hh : d ≤ start n) (he : d ∣ n-p) : ¬ (n-p).Prime := by
  intro h
  have hr := hw.right
  have ht := (mem_Ioc.mp hp).2
  unfold start at hh
  unfold stop at hr
  rcases (Nat.dvd_prime h).mp he with h1|h1 <;> omega

lemma both_joint_large (h : Ready n Q C T) (hw : Piece n a b) (hs : Span Q K r q e d)
    (hh : q*K ≤ start n) (he : 1 < e) : |bothAt n a b Q e d| ≤ rawPrice n Q K r q := by
  refine (le_of_eq (congrArg abs ?_)).trans (raw_large h (hw.frame h.big h.high) hs he)
  rw [bothAt,arena,sum_filter,rawSum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1,_⟩ := h.both_large hw hp
  by_cases hv : e ∣ p
  · by_cases hy : d ∣ n-p
    · rw [ite_eq_left (And.intro (drop_prime he hs.limits.1 h1 hv)
        (short_factor hw hp hs.limits.2.1 (hs.limits.2.2.trans hh) hy))]
    simp [divides,hy]
  simp [divides,hv]

#print axioms raw_price_nn
#print axioms raw_large
#print axioms short_factor
#print axioms both_joint_large

end ZwsAudit.PrimeMark
end
