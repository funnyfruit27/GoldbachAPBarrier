import ZwsCheckPrimeMarkVeilIdentity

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

lemma coupledRaw_bound (h : BandData n α θ m) {a b c : ℝ}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : |c| ≤ a+b-1) (x : ZMod (lawMod n α)) :
    coupledRaw n α θ m a b c x ∈ Set.Icc (0:ℝ) 2 := by
  have h1 (z t : ℝ) (hz : z ≤ 1) (ht : |t| ≤ 1) : |(1-z)*t| ≤ 1-z := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hz)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hz) ht
  have h2 := abs_le.mp (h1 a _ ha (rawProduct_bound h false x))
  have h3 := abs_le.mp (h1 b _ hb (rawProduct_bound h false ((n:ZMod (lawMod n α))-x)))
  have h4 : |c*rawProduct n α θ m true x| ≤ a+b-1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg c) (rawProduct_bound h _ _)).trans hc
  rw [Set.mem_Icc,coupledRaw]
  constructor <;> linarith only [h2,h3,abs_le.mp h4]

lemma raw_reverse_cancels (h : BandData n α θ m) [NeZero d] (hd : d ∣ lawMod n α)
    (hc : ShelfTest n α θ m d) (f : ZMod d → ℝ) :
    (∑ x : ZMod (lawMod n α), f (ZMod.castHom hd (ZMod d) x) *
      rawProduct n α θ m false ((n:ZMod (lawMod n α))-x)) = 0 := by
  rw [← (Equiv.subLeft (n:ZMod (lawMod n α))).sum_comp]
  refine Eq.trans (sum_congr rfl ?_)
    (raw_cancels h hd hc false (fun u => f ((n:ZMod d)-u)))
  intro x _
  simp only [Equiv.subLeft_apply,sub_sub_cancel,map_sub,map_natCast]

lemma raw_uniform (h : BandData n α θ m) [NeZero d] (hd : d ∣ lawMod n α)
    (hc : ShelfTest n α θ m d) (a b c : ℝ) (f : ZMod d → ℝ) :
    (∑ x : ZMod (lawMod n α), coupledRaw n α θ m a b c x * f (ZMod.castHom hd (ZMod d) x)) =
      ∑ x : ZMod (lawMod n α), f (ZMod.castHom hd (ZMod d) x) := by
  simp only [mul_comm (coupledRaw n α θ m a b c _)]
  simp only [coupledRaw,mul_sub,mul_one,
    mul_left_comm (f _) (1-a),mul_left_comm (f _) (1-b),mul_left_comm (f _) c,
    sum_sub_distrib,←mul_sum,raw_cancels h hd hc,raw_reverse_cancels h hd hc,mul_zero,sub_zero]

lemma raw_unit_uniform (h : BandData n α θ m) [NeZero d] (hd : d ∣ lawMod n α)
    (hc : ShelfTest n α θ m d) (a b c : ℝ) (f : ZMod d → ℝ) :
    (∑ u : (ZMod (lawMod n α))ˣ, coupledRaw n α θ m a b c u * unitProbe hd f u) =
      a * ∑ u : (ZMod (lawMod n α))ˣ, unitProbe hd f u := by
  have hh := marked_cancels h hd hc f
  simp only [twinVal] at hh
  have hu (u : (ZMod (lawMod n α))ˣ) := coupledRaw_on_unit h u.isUnit a b c
  simp only [hu,sub_mul,
    mul_assoc (1-b+c),mul_comm (unitProduct _ _ _ _ _) (unitProbe hd f _),
    sum_sub_distrib,← mul_sum,hh,mul_zero,sub_zero]

#print axioms coupledRaw_bound
#print axioms raw_reverse_cancels
#print axioms raw_uniform
#print axioms raw_unit_uniform

end ZwsAudit.PrimeMark
end
