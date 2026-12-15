import ZwsCheckPrimeMarkGridData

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

/-- A Fourier mode in the gap between 0 and the first nonzero tested frequency. -/
def slowRoot (Q : ℕ) := Complex.exp (((π/(2*(Q:ℝ)):ℝ):ℂ)*Complex.I)

lemma slow_norm (Q : ℕ) : ‖slowRoot Q‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma slow_power (Q d : ℕ) :
    slowRoot Q ^ d = Complex.exp ((((d:ℝ)*(π/(2*(Q:ℝ))):ℝ):ℂ)*Complex.I) := by
  rw [slowRoot,←Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma slow_cycle (hq : 0 < Q) : slowRoot Q ^ (4*Q) = 1 := by
  rw [slow_power]
  have he : ((4*Q:ℕ):ℝ)*(π/(2*(Q:ℝ))) = 2*π := by
    push_cast
    field_simp
    norm_num
  rw [he]
  push_cast
  exact Complex.exp_two_pi_mul_I

lemma slow_gap (hd : 0 < d) (ht : d ≤ Q) :
    (d:ℝ)/Q ≤ ‖slowRoot Q ^ d - 1‖ := by
  have hq : 0 < Q := hd.trans_le ht
  have hp : (d:ℝ) ≤ Q := by exact_mod_cast ht
  have hx : (d:ℝ)*(π/(2*(Q:ℝ))) ≤ π/2 := by
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hp Real.pi_pos.le]
  have ht' := Real.mul_le_sin (by positivity) hx
  have hy : 2/π*((d:ℝ)*(π/(2*(Q:ℝ)))) = (d:ℝ)/Q := by field_simp
  rw [hy] at ht'
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,Complex.one_im,sub_zero,slow_power]
  change _ ≤ |(Complex.exp ((((d:ℝ)*(π/(2*(Q:ℝ))):ℝ):ℂ)*Complex.I)).im|
  rw [Complex.exp_ofReal_mul_I_im]
  exact ht'.trans (le_abs_self _)

lemma slow_ne (hd : 0 < d) (ht : d ≤ Q) : slowRoot Q ^ d ≠ 1 := by
  have hq : 0 < Q := hd.trans_le ht
  have hh := lt_of_lt_of_le (by positivity : 0 < (d:ℝ)/Q) (slow_gap hd ht)
  exact sub_ne_zero.mp (norm_pos_iff.mp hh)

#print axioms slow_norm
#print axioms slow_power
#print axioms slow_cycle
#print axioms slow_gap
#print axioms slow_ne

end ZwsAudit.PrimeMark
end
