import ZwsCheckPrimeMarkCollect

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

def edgeAt (n D : ℕ) (U : Finset ℕ) :=
  ∑ p ∈ U.filter (beyond D), fare D (standard n) p * log n ^ 2

theorem small_edge (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n (cut n (outer l)) p) →
      edgeAt n (ceilingAt n (inner l)) U ≤ ε * capacityAt n := by
  obtain ⟨C,hc,h⟩ := flexible
  filter_upwards [eventually_ge_atTop 3,Crown.rate_small (C * 2^20 * 640^2) he]
    with l hl hl1
  have hk : 6 ≤ inner l := by unfold inner;omega
  have hi : 6 ≤ outer l := by unfold outer;omega
  filter_upwards [h _ hi,edge_price hk,cut_ge_nat (inner l) 4,eventually_ge_atTop 2]
    with n hv hp hz hn ev U hu
  have hd := (scale_safe hk hz).1
  have hs := capacity_nonneg hn ev
  have hm : CapAt n (outer l) C := hv ev
  refine (volume (U:=U.filter (beyond (ceilingAt n (inner l)))) hm ((cut_dec n hi).trans hd)
    (fun p h1 => hu p (mem_filter.mp h1).1) (fun p h1 r hr hx =>
      hd.trans_lt ((mem_filter.mp h1).2 r hr hx))).trans ?_
  have hx : 0 ≤ price (ceilingAt n (inner l)) (standard n) :=
    sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hp 2)
    (by positivity : 0 ≤ C * 2^outer l * capacityAt n)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl1.le hs)
  unfold outer inner Crown.unitRate
  rw [pow_add,mul_comm 3 l,mul_comm 2 l,pow_mul,pow_mul]
  field_simp

#print axioms small_edge

end ZwsAudit.PrimeMark
end
