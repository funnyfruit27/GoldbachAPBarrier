import ZwsCheckPrimeMarkPolarFloor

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

variable {ι : Type} {s : Finset ι} {d e : ι → ℕ} {c : ι → ℝ}

lemma mix_identity (s : Finset ι) (d e : ι → ℕ) (n : ℕ) (c : ι → ℝ) (Z : ℝ) :
    quadEval s c (mixModel n d e Z) =
      quadEval s c (mixFixed n d e) + (Z - capacityAt n / 4) * (∑ i ∈ s, c i)^2 := by
  unfold mixModel
  rw [quad_eval_add,quad_eval_const]

lemma mix_translate (s : Finset ι) (d e : ι → ℕ) (n : ℕ) (c : ι → ℝ) (Z T : ℝ) :
    quadEval s c (mixModel n d e Z) - quadEval s c (mixModel n d e T) =
      (Z-T)*(∑ i ∈ s, c i)^2 := by
  rw [mix_identity,mix_identity]
  ring

theorem mix_blind (hs : ∑ i ∈ s, c i = 0) (d e : ι → ℕ) (n : ℕ) (Z T : ℝ) :
    quadEval s c (mixModel n d e Z) = quadEval s c (mixModel n d e T) := by
  rw [← sub_eq_zero,mix_translate,hs]
  ring

theorem mix_signal (hs : ∑ i ∈ s, c i = 1) (d e : ι → ℕ) (n : ℕ) (Z : ℝ) :
    quadEval s c (mixModel n d e Z) = quadEval s c (mixModel n d e 0) + Z := by
  have hh := mix_translate s d e n c Z 0
  rw [hs,one_pow,mul_one,sub_zero] at hh
  linarith only [hh]

theorem mix_model_lower (h0 : 0 ≤ α) (ha : α < 1/4) (hc : 0 < C) (hb : (C+1)*α < 1) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (s : Finset ι) (d e : ι → ℕ), MixSpace n α s d e →
      ∀ (c : ι → ℝ) (Z : ℝ), ((C^2-1)/4 * capacityAt n + Z) * (∑ i ∈ s, c i)^2 ≤
        quadEval s c (mixModel n d e Z) := by
  filter_upwards [mix_lower (ι:=ι) h0 ha hc hb] with n hh ev s d e hs c Z
  rw [mix_identity]
  linarith only [hh ev _ _ _ hs c]

theorem mix_null (h0 : 0 ≤ α) (ha : α < 1/4) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (s : Finset ι) (d e : ι → ℕ), MixSpace n α s d e →
      (∀ c : ι → ℝ, 2 * capacityAt n * (∑ i ∈ s, c i)^2 ≤ quadEval s c (mixModel n d e 0)) ∧
      ∀ Z : ℝ, -(2 * capacityAt n) ≤ Z → posOn s (mixModel n d e Z) := by
  filter_upwards [mix_model_lower (ι:=ι) h0 ha (by norm_num : (0:ℝ)<3) (by linarith)]
    with n hl ev s d e hs
  have hx (c : ι → ℝ) (Z : ℝ) := hl ev s d e hs c Z
  simp only [show ((3:ℝ)^2-1)/4 = 2 by norm_num] at hx
  constructor
  · intro c
    simpa only [add_zero] using hx c 0
  intro Z hz c
  exact (mul_nonneg (by linarith only [hz] : 0 ≤ 2*capacityAt n+Z) (sq_nonneg _)).trans
    (hx c Z)

theorem mix_no_psd_test (h0 : 0 ≤ α) (ha : α < 1/4) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (s : Finset ι) (d e : ι → ℕ), MixSpace n α s d e →
      ¬ (∀ Z : ℝ, 0 ≤ Z → posOn s (mixModel n d e Z) → 0 < Z) := by
  filter_upwards [mix_null (ι:=ι) h0 ha,eventually_ge_atTop 2] with n hl hn ev s d e hs hh
  have hx := capacity_nonneg hn ev
  exact (lt_irrefl (0:ℝ)) (hh 0 le_rfl ((hl ev s d e hs).2 0 (by linarith only [hx])))

#print axioms mix_identity
#print axioms mix_translate
#print axioms mix_blind
#print axioms mix_signal
#print axioms mix_model_lower
#print axioms mix_null
#print axioms mix_no_psd_test

end ZwsAudit.PrimeMark
end
