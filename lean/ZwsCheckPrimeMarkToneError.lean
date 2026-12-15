import ZwsCheckPrimeMarkToneMass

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

theorem ToneRoom.low (h : ToneRoom U Q r a b)
    (B : GridRead Q) (hc : ∀ v, |B.test v| ≤ C) :
    |∑ p ∈ U, ripple Q r a b p * B.val p| ≤ (b:ℝ)*(C/2^r) := by
  have he := congrArg Complex.re (soft_sum h.room (toneRead Q B.val))
  have hu := norm_sum_le_of_le (range b) (n:=fun _ => C/2^r)
    (f:=fun t => toneSmooth (4*Q) (toneRead Q B.val) r (a+t))
    (fun t _ => grid_smooth B hc r (a+t))
  simp only [sum_const,card_range,nsmul_eq_mul] at hu
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,toneRead,mul_zero] at he
  simp only [ripple,slowCos,mul_assoc]
  rw [he,←Complex.re_sum]
  exact (Complex.abs_re_le_norm _).trans hu

theorem ToneRoom.large (h : ToneRoom U Q r a b) :
    (b:ℝ)/2 ≤ ∑ p ∈ U, |ripple Q r a b p| := by
  rw [← h.signal]
  refine sum_le_sum fun p _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (slowCos_bound Q p)

theorem ToneRoom.cost (h : ToneRoom U Q r a b) (hb : 0 < b)
    {ι : Type} (s : Finset ι) (B : ι → GridRead Q) (c : ι → ℝ)
    (hc : ∀ i ∈ s, ∀ v, |(B i).test v| ≤ c i)
    (ht : ∀ p ∈ U, (∑ i ∈ s, (B i).val p) = slowCos Q p) :
    2^(r-1) ≤ ∑ i ∈ s, c i := by
  have he : (b:ℝ)/2 = ∑ i ∈ s, ∑ p ∈ U, ripple Q r a b p * (B i).val p := by
    rw [←h.signal,sum_comm]
    exact sum_congr rfl fun p hp => by rw [←mul_sum,ht p hp]
  have h1 : (b:ℝ)/2 ≤ ∑ i ∈ s, (b:ℝ)*(c i/2^r) := by
    rw [he]
    exact sum_le_sum fun i hi => (le_abs_self _).trans (h.low _ (hc i hi))
  rw [←mul_sum,←sum_div] at h1
  have h2 : (1:ℝ)/2 ≤ (∑ i ∈ s, c i)/2^r := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < b)
    linarith only [h1]
  rw [le_div_iff₀ (by positivity),show r = (r-1)+1 from (Nat.sub_add_cancel h.hr).symm,
    pow_succ] at h2
  linarith only [h2]

#print axioms ToneRoom.low
#print axioms ToneRoom.large
#print axioms ToneRoom.cost

end ZwsAudit.PrimeMark
end
