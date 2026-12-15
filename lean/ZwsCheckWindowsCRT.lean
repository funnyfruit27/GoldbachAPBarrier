import ZwsCheckWindowsPrime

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

lemma lcm_n (he : e ∈ band n) (hd : d ∈ band n) : e.lcm d ≤ n := by
  apply le_trans (Nat.le_of_dvd (Nat.mul_pos (in_band he).1 (in_band hd).1) (Nat.lcm_dvd_mul e d))
  have h := (mul_le_mul (in_band he).2.1 (in_band hd).2.1 (by positivity)
    (sqrt_nonneg _)).trans_eq (mul_self_sqrt (Nat.cast_nonneg n))
  exact_mod_cast h

lemma rate_sandwich (n e d : ℕ) : 0 ≤ rate n e d ∧ rate n e d ≤ (e.lcm d:ℝ)⁻¹ := by
  unfold rate
  split
  · exact ⟨by positivity,le_rfl⟩
  exact ⟨le_rfl,by positivity⟩

theorem crt_total (hw : Frame n a b) (he : e ∈ band n) (hd : d ∈ band n) :
    ∑ p ∈ Ioc a b, |Coupled.delta n e d p| ≤ 4 * n * (e.lcm d:ℝ)⁻¹ := by
  have h1 := (in_band he).1
  have h2 := (in_band hd).1
  have h := (le_abs_self _).trans (crt_count h1 h2 hw.sorted hw.ab.2.2)
  simp only [Coupled.delta,sum_sub_distrib] at h
  obtain ⟨hl,hh⟩ := rate_sandwich n e d
  have hq : (0:ℝ) < e.lcm d := by exact_mod_cast Nat.lcm_pos h1 h2
  have h3 : 1 ≤ (n:ℝ) * (e.lcm d:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,one_le_div hq]
    exact_mod_cast lcm_n he hd
  have h4 : ∑ _p ∈ Ioc a b, rate n e d ≤ (n:ℝ) * (e.lcm d:ℝ)⁻¹ := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    exact mul_le_mul (Nat.cast_le.mpr ((Nat.sub_le b a).trans hw.ab.2.2)) hh hl (by positivity)
  refine (sum_le_sum (g:=fun p => pairMask n e d p + rate n e d) fun p _ => ?_).trans ?_
  · refine (abs_sub _ _).trans ?_
    have hu : 0 ≤ pairMask n e d p := by unfold pairMask; split <;> norm_num
    rw [abs_of_nonneg hu,abs_of_nonneg hl]
  rw [sum_add_distrib]
  linarith only [h,h3,h4]

#print axioms lcm_n
#print axioms crt_total

end ZwsAudit.Windows
end
