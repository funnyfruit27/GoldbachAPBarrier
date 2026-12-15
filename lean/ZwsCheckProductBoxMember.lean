import ZwsCheckProductBoxValue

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

def picked (y n : ℕ) := (pool y).filter fun p => n-p ∈ pool y

lemma pair_info (hy : 10 ≤ y) (hp : p ∈ picked y n) :
    p ∈ pool y ∧ n-p ∈ pool y ∧ Twins.both n y p ∧
      corridor y n ∧ p ∈ Ioc (start n) (stop n) := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨hu,hv⟩ := pool_range h1
  obtain ⟨hw,hx⟩ := pool_range h2
  have ha := pool_shape hy h1
  have hb := pool_shape hy h2
  refine ⟨h1,h2,⟨ha.1,by omega,ha.2.2.2.2,hb.2.2.2.2⟩,⟨by omega,by omega⟩,?_⟩
  rw [mem_Ioc,start,stop]
  omega

lemma pass_screen (h : beyond y p) (hz : z ≤ y) :
    p.Coprime (Crown.screen z) := by
  by_contra hh
  obtain ⟨q,hq,hd,hv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  exact (h q hq hd).not_ge ((Crown.screen_bound z _ hq hv).trans hz)

lemma is_common (hy : 10 ≤ y) (hi : 7 ≤ i) (hj : 7 ≤ j) (hp : p ∈ picked y n) :
    p ∈ Crown.common n i j := by
  obtain ⟨ha,hb,hc,hd,he⟩ := pair_info hy hp
  obtain ⟨_,h1,h2,h3,h4⟩ := pool_shape hy ha
  obtain ⟨_,h5,h6,h7,h8⟩ := pool_shape hy hb
  have hx := small_border hy hd i
  have hz := small_root hy hd hi
  have ht : 3 ≤ depthAt i := by unfold depthAt;omega
  unfold Crown.common Crown.roster Crown.chosen kept refined modest clipped arena
  simp only [mem_filter]
  exact ⟨⟨⟨⟨⟨⟨he,h1,h5⟩,hc.1,hc.2.1,
    fun q hq hv => hz.trans_lt (h4 q hq hv),fun q hq hv => hz.trans_lt (h8 q hq hv)⟩,
    max_le (h3.trans ht) (h7.trans ht)⟩,h2,h6⟩,gap hy hd hj ha⟩,
    pass_screen h4 hx,pass_screen h8 hx⟩

theorem is_strong (hy : 10 ≤ y) (hi : 7 ≤ i) (hj : 7 ≤ j) :
    picked y n ⊆ Crown.strong n i j := by
  intro p hp
  obtain ⟨ha,_,_,hd,_⟩ := pair_info hy hp
  have ht : Crown.slopeAt i * log n ≤ log n / 2 :=
    (mul_le_mul_of_nonneg_right (scale_ok i) (log_nn _)).trans_eq (by ring)
  exact mem_filter.mpr ⟨is_common hy hi hj hp,(deep hy hd ha).trans_le (neg_le_neg ht)⟩

#print axioms pair_info
#print axioms is_common
#print axioms is_strong

end ZwsAudit.ProductBox
end
