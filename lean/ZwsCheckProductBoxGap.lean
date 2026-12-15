import ZwsCheckProductBoxGeometry

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma tiny_factor (hy : 10 ≤ y) (he : eligible y r s t)
    (hd : d = 1 ∨ d = r ∨ d = s) : d ≤ y^12 := by
  have h0 : 1 ≤ y := by omega
  rcases hd with rfl|rfl|rfl
  · exact one_le_pow₀ h0
  · exact (in_slice.mp he.1).2.2.trans (Nat.pow_le_pow_right h0 (by decide))
  exact (in_slice.mp he.2.1).2.2

lemma gap (hy : 10 ≤ y) (h : corridor y n) (hj : 7 ≤ j)
    (hp : p ∈ pool y) : separated (standard n) (Twins.cut n j) p := by
  obtain ⟨r,s,t,he,rfl⟩ := in_pool.mp hp
  obtain ⟨ha,hb⟩ := main_cut hy h
  have hq := small_root hy h hj
  intro d hd hm
  have hu : d ≤ y^18 := hm.trans ((Nat.mul_le_mul hb hq).trans_eq (pow_succ y 17).symm)
  have hg := tiny_factor hy he (divisor_triad hy he hd hu)
  exact (Nat.mul_le_mul hg hq).trans
    ((le_of_eq (pow_succ y 12).symm).trans ((Nat.pow_le_pow_right
      (by omega : 1 ≤ y) (by decide : 13 ≤ 15)).trans ha))

lemma selected (hy : 10 ≤ y) (h : corridor y n) (he : eligible y r s t) :
    (r*s*t).divisors.filter (· ≤ standard n) = {1,r,s} := by
  have hr := (in_slice.mp he.1).1.pos
  have hs := (in_slice.mp he.2.1).1.pos
  have ht := (t_prime he).pos
  obtain ⟨ha,hb⟩ := main_cut hy h
  have h0 : 1 ≤ y := by omega
  ext d
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · intro hd
    exact divisor_triad hy he hd.1 (hd.2.trans (hb.trans (Nat.pow_le_pow_right h0 (by decide))))
  intro hd
  refine ⟨Nat.mem_divisors.mpr ⟨?_,by positivity⟩,
    (tiny_factor hy he hd).trans ((Nat.pow_le_pow_right h0 (by decide : 12 ≤ 15)).trans ha)⟩
  rcases hd with rfl|rfl|rfl
  · exact one_dvd _
  · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

#print axioms gap
#print axioms selected

end ZwsAudit.ProductBox
end
