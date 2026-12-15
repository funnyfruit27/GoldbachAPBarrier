import ZwsCheckCoupledRows

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem single_form (hw : Frame n a b) (hc : 0 ≤ C) (h : Rows n a b C)
    (hd : d ∈ band n) : |lineError n a b d| ≤ major C n d * form d n := by
  have ha : (d:ℝ) ≤ a := by
    exact (in_band hd).2.1.trans hw.root
  have hb := h d (in_band hd).1 (by exact_mod_cast ha)
  have hm : Antitone (fun p : ℕ => form d (n-p)) :=
    fun _ _ h' => form_mono _ (Nat.sub_le_sub_left h' _)
  refine (abel (f:=residual n d) (C:=major C n d) hw.sorted hm (fun _ => form_nn _ _)
    (fun j h₁ h₂ => ?_)).trans ?_
  · rw [first_rows h₁]
    exact hb _ h₁ h₂
  have hx : 0 < log n := by linarith [hw.high]
  exact mul_le_mul_of_nonneg_left (form_mono _ (Nat.sub_le ..))
    (by unfold major; positivity)

theorem sharp_frame (hw : Frame n a b) (hc : 0 ≤ C) (h : Rows n a b C) :
    |correction n a b| ≤ asymPrice (15728640*C) n := by
  have hn := hw.large
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (account (by omega : 1<n) hc))
  apply sum_le_sum
  intro d hd
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le d)).trans (single_form hw hc h hd)

lemma cross_rewrite (hw : Frame n a b) :
    signal n a b = ∑ d ∈ band n,
      mob d * ∑ p ∈ Ioc a b, sample n d p * form d (n-p) := by
  have hn := hw.large
  rw [signal,samples,sum_filter]
  simp_rw [mul_sum]
  rw [sum_comm (s:=band n)]
  refine sum_congr rfl fun p hp => ?_
  have hu := (mem_Ioc.mp hp).2
  have hv := hw.upper
  by_cases hp : p.Prime
  · rw [ite_eq_left hp,thin (by omega : 1<n) (by omega : 0<n-p) (Nat.sub_le ..),mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [sample]
    by_cases hd : d ∣ n-p <;> simp [hp,hd]
    ring
  simp [sample,hp]

theorem cross_formula (hw : Frame n a b) : signal n a b - model n a b = correction n a b := by
  rw [cross_rewrite hw,model,correction,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub,lineError,sumForm,mul_sum,← sum_sub_distrib]
  simp only [Quint.residual,sub_mul]

theorem frame_signal (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b, Frame n a b →
      |signal n a b - model n a b| ≤ asymPrice C n := by
  obtain ⟨D,hD,hr⟩ := primes g
  refine ⟨15728640*D,by positivity,?_⟩
  filter_upwards [hr] with n h a b hw
  rw [cross_formula hw]
  exact sharp_frame hw hD.le (h a b hw)

#print axioms sharp_frame
#print axioms frame_signal

end ZwsAudit.Coupled
end
