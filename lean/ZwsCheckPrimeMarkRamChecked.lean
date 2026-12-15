import ZwsCheckPrimeMarkRamFrozen
import ZwsCheckPrimeMarkRamSeparate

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

local notation "τ" => Rougher.tau

lemma boundary_fee (hw : RamWindow n D) (hp : p ≤ n) :
    ∀ i ∈ (boundaryForm n D p).pool, |(boundaryForm n D p).amp i| ≤ ramFee n := by
  intro z hz
  obtain ⟨h1,h2,h3,h4⟩ := lattice_info hz
  have hA := local_price hw.price (hw.parts.1 (mem_Ioc.mpr ⟨h1,h2⟩)) p
  have hB := local_price hw.price (hw.parts.2 h3) p
  have hC : |gateRule n z.2.2| ≤ 1 := (binomial_ok _ _ _).2 _ h4
  change |latticeWeight n z p| ≤ ramFee n
  rw [latticeWeight,abs_mul,abs_mul,abs_mul,abs_of_nonneg (log_nn p)]
  have h0 := log_nn n
  have hh := mul_le_mul (log_order hp) hA (abs_nonneg _) h0
  have ht := mul_le_mul hh hB (abs_nonneg _) (by positivity)
  exact (mul_le_mul ht hC (abs_nonneg _) (by positivity)).trans
    ((show _ ≤ 4 * log n ^ 9 by exact le_of_eq (by ring)).trans (ram_fee_log _))

lemma boundary_point (hw : RamWindow n D) (hp : p ≤ n) (hr : 0 < r) :
    |(boundaryForm n D p).evalAt r| ≤ ramFee n * τ r ^ 3 := by
  have hA := frozenSum_cap hw.price hw.parts.1 hr p
  have hB := frozenSum_cap hw.price hw.parts.2 hr p
  have hC := binomial_cap hr hw.zpos (sweepDepth n)
  rw [boundary_eval hw.zpos,abs_mul,abs_mul,abs_mul,abs_of_nonneg (log_nn p)]
  have h0 := log_nn n
  have h1 := tau_nn r
  have hh := mul_le_mul (log_order hp) hA (abs_nonneg _) h0
  have ht := mul_le_mul hh hB (abs_nonneg _) (by positivity)
  refine (mul_le_mul ht hC (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ram_fee_log n) (by positivity : 0 ≤ τ r^3))
  exact le_of_eq (by ring)

theorem boundary_prepared (hw : RamWindow n D) (hp : p ≤ n) :
    Prepared n (boundaryForm n D p) := by
  obtain ⟨hm,hk⟩ := boundary_volume hw p
  refine ⟨hm,hk,boundary_fee hw hp,fun _ hr => boundary_point hw hp hr,?_⟩
  intro r hr hs ht
  rw [boundary_eval hw.zpos,binomial_small hr hs,ite_eq_right ht,mul_zero]

#print axioms boundary_fee
#print axioms boundary_point
#print axioms boundary_prepared

end ZwsAudit.PrimeMark
end
