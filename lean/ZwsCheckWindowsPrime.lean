import ZwsCheckWindowsLayout
import Conjectures.Goldbach.MontgomeryVaughan1973BrunTitchmarshExplicit

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma band_le (hw : Frame n a b) (hd : d ∈ band n) : d ≤ a := by
  exact_mod_cast ((in_band hd).2.1.trans hw.root)

lemma sqrt_log (hw : Frame n a b) (hd : d ∈ band n) :
    log n / 2 ≤ log ((n:ℝ)/d) := by
  have hl : 0 < n := by have := hw.large;omega
  have hp := (in_band hd).1
  have g := Real.log_sqrt (Nat.cast_nonneg n)
  rw [← g]
  refine log_le_log (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
  exact (mul_le_mul_of_nonneg_left (in_band hd).2.1 (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt (Nat.cast_nonneg _))

lemma bt_prime (hw : Frame n a b) (hd : d ∈ band n) :
    |AP n (samples a b) logWeight d| ≤ 4 * n * (d.totient:ℝ)⁻¹ := by
  have h1 := (in_band hd).1
  have h2 := band_le hw hd
  by_cases h : n.Coprime d
  · have hx : d < n := by
      have := hw.sorted
      have := hw.upper
      have := hw.large
      omega
    have hg := Conjectures.Goldbach.MontgomeryVaughan1973BrunTitchmarshExplicit n d n h1 hx h
    have hg' : ((((Icc 2 n).filter (fun p : ℕ => p.Prime ∧ p % d = n % d)).card : ℝ)
        ≤ 2 * (n:ℝ) / ((d.totient:ℝ) * log ((n:ℝ)/d))) := by
      convert hg using 1
      exact congrArg (fun s : Finset ℕ => (s.card:ℝ)) (Finset.filter_congr_decidable _ _ _).symm
    have hu : (samples a b).filter (fun p => d ∣ n-p) ⊆
        (Icc 2 n).filter (fun p => p.Prime ∧ p % d = n % d) := by
      intro p hp
      obtain ⟨hp,hc⟩ := mem_filter.mp hp
      obtain ⟨ht,hp⟩ := mem_filter.mp hp
      have hh := (mem_Ioc.mp ht).2.trans hw.ab.2.2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hh⟩,hp,(Nat.modEq_iff_dvd' hh).mpr hc⟩
    have hl : 0 < log n := by linarith [hw.high]
    rw [AP]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (g:=fun _ => log n) (fun p hp => ?_)).trans ?_
    · obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
      rw [logWeight,abs_of_nonneg (log_nn p)]
      exact log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast h2.trans hw.ab.2.2)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hu)).trans hg') hl.le).trans ?_
    have ht : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr h1
    have hv := sqrt_log hw hd
    have ha : 0 < log ((n:ℝ)/d) := by linarith
    field_simp
    linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [outside_ap hw h2 h h1,abs_zero]
  positivity

lemma local_nonnegative (n d : ℕ) : 0 ≤ localMass n d := by
  unfold localMass
  split <;> positivity

theorem ap_total (hw : Frame n a b) (hd : d ∈ band n) :
    ∑ p ∈ Ioc a b, |residual n d p| ≤ 5 * n * (d.totient:ℝ)⁻¹ := by
  have he : ∑ p ∈ Ioc a b, sample n d p = AP n (samples a b) logWeight d := by
    rw [AP,samples,filter_filter,sum_filter]
    rfl
  have hm : localMass n d ≤ (d.totient:ℝ)⁻¹ := by
    unfold localMass
    split
    · exact le_rfl
    positivity
  calc
    _ ≤ ∑ p ∈ Ioc a b, (sample n d p + localMass n d) := by
      refine sum_le_sum fun p _ => (abs_sub _ _).trans ?_
      have hs : 0 ≤ sample n d p := by
        unfold sample logWeight
        split
        · exact log_nn _
        exact le_rfl
      rw [abs_of_nonneg hs,abs_of_nonneg (local_nonnegative n d)]
    _ ≤ _ := by
      rw [sum_add_distrib,he,sum_const,nsmul_eq_mul,Nat.card_Ioc]
      have h := (le_abs_self _).trans (bt_prime hw hd)
      have u := mul_le_mul (Nat.cast_le.mpr ((Nat.sub_le b a).trans hw.ab.2.2)) hm
        (local_nonnegative n d) (Nat.cast_nonneg n)
      linarith only [h,u]

#print axioms sqrt_log
#print axioms bt_prime
#print axioms ap_total

end ZwsAudit.Windows
end
