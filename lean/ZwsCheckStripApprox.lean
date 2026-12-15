import ZwsCheckStripSign

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma standard_upper (hn : 4096 ≤ n) :
    8 * standard n ≤ n ∧ 1 ≤ standard n := by
  have hq : permitted n (standard n) := (standard_scale hn).ok
  have ht : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have ha : √(n:ℝ) ≤ (n:ℝ) := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
  exact ⟨Nat.cast_le.mp (hq.2.trans ha),hq.1⟩

lemma narrow (hr : R ≤ S) (h : separated Q S p) : separated Q R p :=
  fun d hd hx => (Nat.mul_le_mul_left d hr).trans
    (h d hd (hx.trans (Nat.mul_le_mul_left _ hr)))

theorem uniform_plain (i : ℕ) (he : 0 < ε) :
    ∃ K : ℕ, 8 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ {p R : ℕ}, K ≤ R →
      0 < p → p ≤ n → Squarefree p → num p ≤ depthAt i → beyond (cut n i) p →
      separated (standard n) R p →
      |profile (standard n) p - plain (standard n) p| ≤ ε*log n := by
  have hc := cost_pos i
  have hl := logScale_pos
  let t := ε / (factorCost i * 33 * logScale)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨K,hK,hw⟩ := choose_width ht
  refine ⟨max 8 K,le_max_left ..,?_⟩
  filter_upwards [late_scale i ht,eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_ge_atTop 1)] with n h hn h1
  intro p R hR hp hx hs hu hb ha
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hy,hq⟩ := standard_upper hn
  have hf := tau_small hp hs hu
  have h2 : (tau p ^ 2 / cut n i) * envelope n ≤ t/2 := by
    have hv := pow_le_pow_left₀ (tau_nn _) hf 2
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv (Nat.cast_nonneg _))
      (env_nn n)).trans h.2
  have h3 := env_nn n
  have h4 : ∀ {d X : ℕ}, 0 < X → d*R ≤ X →
      10*((d:ℝ)/X)^(1/4:ℝ)*reserve ≤ t/2 :=
    fun {_ _} a b => hw a ((Nat.mul_le_mul_left _ (by omega : K ≤ R)).trans b)
  refine (plain_close hn1 hq hy hx (by omega : 8 ≤ R) ha hs hb h.1 h2 ht h4).trans ?_
  refine (mul_le_mul hf (mul_le_mul_of_nonneg_left (env_compare h1)
    (show 0 ≤ 33*t by positivity)) (by positivity) hc.le).trans_eq ?_
  unfold t
  field_simp

#print axioms uniform_plain

end ZwsAudit.Strip
end
