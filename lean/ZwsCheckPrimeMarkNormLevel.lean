import ZwsCheckPrimeMarkNormPSD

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

def levelPrice := levelSum 1 + 10 * Strip.reserve

lemma level_at (hx : 1 ≤ X) : levelSum X ≤ log X + levelPrice := by
  have hh := Strip.translate hx hx
  rw [Nat.div_self hx,div_self (by positivity : (X:ℝ) ≠ 0),Real.one_rpow] at hh
  rw [levelPrice]
  linarith only [(abs_le.mp hh).1]

lemma level_power (hb : α < β) : ∀ᶠ n : ℕ in atTop,
    ∀ D ∈ Icc 1 (powerAt n α), 1 ≤ gateCut n →
      levelSum (D * gateCut n) ≤ β * log n + levelPrice := by
  obtain ⟨k,hk⟩ := (exp_gain (sub_pos.mpr hb) ((1:ℕ):ℝ)).exists
  filter_upwards [lattice_cut_below k,eventually_ge_atTop 1] with n hh hn D hd hz
  have hc := shrink_power hn hk
  rw [pow_one] at hc
  have ht : ((D*gateCut n:ℕ):ℝ) ≤ (n:ℝ)^β :=
    by
      refine le_trans ?_ hc
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.mul_le_mul (mem_Icc.mp hd).2 hh)
  have hr : 1 ≤ D * gateCut n := Nat.mul_pos (mem_Icc.mp hd).1 hz
  have hu := Real.log_le_log (by positivity : 0 < ((D*gateCut n:ℕ):ℝ)) ht
  rw [Real.log_rpow (by positivity : 0 < (n:ℝ))] at hu
  exact (level_at hr).trans (add_le_add_left hu _)

lemma log_inner (hn : 1 ≤ n) (hb : 3*n ≤ 8*p) :
    log n - 1 ≤ log p := by
  have hx : (n:ℝ) ≤ 8/3 * p := by
    have hu : 3*(n:ℝ) ≤ 8*p := by exact_mod_cast hb
    linarith
  have ht : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hs : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh := Real.log_le_log hs hx
  rw [Real.log_mul (by norm_num) ht.ne'] at hh
  have hr : Real.log (8/3) < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<8/3)).mpr
      ((by norm_num : (8:ℝ)/3 < 2.7182818283).trans Real.exp_one_gt_d9)
  linarith only [hh,hr]

theorem level_compare (hc : 0 < C) (hb : C*α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ Icc 1 (powerAt n α), 1 ≤ gateCut n →
      C * levelSum (D * gateCut n) ≤ log n - 1 := by
  obtain ⟨β,h1,h2⟩ := exists_between (show α < 1/C by
    rw [lt_div_iff₀ hc,mul_comm];exact hb)
  have ht : 0 < 1-C*β := sub_pos.mpr (by rw [mul_comm];exact (lt_div_iff₀ hc).mp h2)
  filter_upwards [level_power h1,logNatTop.eventually
    (eventually_ge_atTop ((C*levelPrice+1)/(1-C*β)))] with n hh hl D hd hz
  have hu := (div_le_iff₀ ht).mp hl
  linarith only [mul_le_mul_of_nonneg_left (hh _ hd hz) hc.le,hu]

#print axioms level_at
#print axioms level_power
#print axioms log_inner
#print axioms level_compare

end ZwsAudit.PrimeMark
end
