import ZwsCheckStripLocal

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

lemma choose_width (hd : 0 < δ) : ∃ R : ℕ, 1 ≤ R ∧
    ∀ {d X : ℕ}, 0 < X → d*R ≤ X →
      10*((d:ℝ)/X)^(1/4:ℝ)*reserve ≤ δ/2 := by
  have hr := reserve_pos
  let x := δ / (20*reserve)
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨R,hR⟩ := exists_nat_gt (1/x^4)
  have hpos := lt_trans (by positivity : (0:ℝ)<1/x^4) hR
  have hp : 1 ≤ R := Nat.cast_pos.mp hpos
  refine ⟨R,hp,?_⟩
  intro d X hX hu
  have h1 : (d:ℝ) * R ≤ X := by exact_mod_cast hu
  have h2 : (d:ℝ)/X ≤ x^4 := by
    have h0 := mul_le_mul_of_nonneg_left hR.le (Nat.cast_nonneg d (α:=ℝ))
    rw [← mul_div_assoc,mul_one] at h0
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (h0.trans h1)
  have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast_mul hx.le,Nat.cast_ofNat,show (4:ℝ)*(1/4)=1 by norm_num,
    Real.rpow_one] at h3
  unfold x at h3
  have := (le_div_iff₀ (by positivity)).mp h3
  linarith

def factorCost (i : ℕ) := (2:ℝ)^depthAt i

lemma cost_pos (i : ℕ) : 0 < factorCost i := by unfold factorCost; positivity

lemma tau_small (hn : 0 < p) (hs : Squarefree p) (hi : num p ≤ depthAt i) :
    tau p ≤ factorCost i := by
  have h := rad_tau hn
  rw [show radical p = p from Nat.prod_primeFactors_of_squarefree hs] at h
  exact h.trans (pow_le_pow_right₀ (by norm_num) hi)

def logScale := 3*(1+Zero.cap)

lemma logScale_pos : 0 < logScale := by
  have := Zero.cap_nn
  unfold logScale
  positivity

lemma env_compare (hl : 1 ≤ log n) : envelope n ≤ logScale * log n := by
  have h := Zero.cap_nn
  unfold envelope logScale
  nlinarith

theorem late_scale (i : ℕ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ cut n i ∧
      (factorCost i ^ 2 / cut n i) * envelope n ≤ δ/2 := by
  filter_upwards [cut_large i 1 (2*factorCost i^2*logScale/δ),
    cut_large i 0 1,logNatTop.eventually (eventually_ge_atTop 1)] with n h h1 hl
  rw [pow_one,div_mul_eq_mul_div] at h
  rw [pow_zero,mul_one] at h1
  have hz : 1 ≤ cut n i := by exact_mod_cast h1
  refine ⟨hz,?_⟩
  have ht := (div_le_iff₀ hd).mp h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [ht,mul_le_mul_of_nonneg_left (env_compare hl) (sq_nonneg (factorCost i))]

#print axioms choose_width
#print axioms late_scale

end ZwsAudit.Strip
end
