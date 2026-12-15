import ZwsCheckPrimeMarkPolarGate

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

def polarBox (n D E : ℕ) :=
  Ioc D (8*standard n) ×ˢ (Icc 1 E ×ˢ Icc 1 (gateCut n))

lemma polar_sub (he : E ≤ D) : polarBox n D E ⊆ latticeBox n D := by
  intro z hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  obtain ⟨ht,hu⟩ := mem_product.mp hb
  exact mem_product.mpr ⟨ha,mem_product.mpr ⟨Icc_subset_Icc_right he ht,hu⟩⟩

def polarForm (n D E p : ℕ) : DivForm Triplet where
  pool := polarBox n D E
  freq := latticeMod
  amp z := latticeWeight n z p
  pos _ h := by
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨ht,hu⟩ := mem_product.mp hb
    exact Nat.lcm_pos (Nat.zero_lt_of_lt (mem_Ioc.mp ha).1)
      (Nat.lcm_pos (mem_Icc.mp ht).1 (mem_Icc.mp hu).1)

def polarMean (n D E p : ℕ) := (polarForm n D E p).avg

lemma polar_eval (hz : 1 ≤ tunedCut n) (D E p r : ℕ) :
    (polarForm n D E p).evalAt r =
      log p * frozenSum n p (Ioc D (8*standard n)) r *
        frozenSum n p (Icc 1 E) r * survivor (sweepDepth n) (tunedCut n) r := by
  have ht : survivor (sweepDepth n) (tunedCut n) r =
      stencil (gateCut n) (gateRule n) r := (binomial_apply hz le_rfl r).symm
  simp only [DivForm.evalAt,polarForm,ht,stencil,frozenSum,polarBox,sum_product]
  conv_rhs => lhs; lhs; rw [mul_sum]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by rw [lattice_dvd,latticeWeight]; ring

lemma polar_point_form (hw : RamWindow n D) (he : E ≤ D) (hp : p ≤ n) (hr : 0 < r) :
    |(polarForm n D E p).evalAt r| ≤ ramFee n * τ r ^ 3 := by
  have hA := frozenSum_cap hw.price hw.parts.1 hr p
  have hB := frozenSum_cap hw.price ((Icc_subset_Icc_right he).trans hw.parts.2) hr p
  have hC := binomial_cap hr hw.zpos (sweepDepth n)
  rw [polar_eval hw.zpos,abs_mul,abs_mul,abs_mul,abs_of_nonneg (log_nn p)]
  have h0 := log_nn n
  have h1 := tau_nn r
  have hh := mul_le_mul (log_order hp) hA (abs_nonneg _) h0
  have ht := mul_le_mul hh hB (abs_nonneg _) (by positivity)
  refine (mul_le_mul ht hC (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ram_fee_log n) (by positivity : 0 ≤ τ r^3))
  exact le_of_eq (by ring)

theorem polar_prepared (hw : RamWindow n D) (he : E ≤ D) (hp : p ≤ n) :
    Prepared n (polarForm n D E p) := by
  obtain ⟨hm,hk⟩ := boundary_volume hw p
  refine ⟨(card_le_card (polar_sub he)).trans hm,
    fun z h => hk z (polar_sub he h),
    fun z h => boundary_fee hw hp z (polar_sub he h),
    fun r hr => polar_point_form hw he hp hr,?_⟩
  intro r hr hs ht
  rw [polar_eval hw.zpos,binomial_small hr hs,ite_eq_right ht,mul_zero]

lemma polar_frozen (hz : 1 ≤ tunedCut n) (hl : 1 ≤ log p) (hd : D ≤ 8*standard n) (E : ℕ) :
    polarGate n D E p = (polarForm n D E p).evalAt p := by
  rw [polarGate,polar_lapse hl,ratio_slab hd,ratio_sum,polar_eval hz]
  rfl

#print axioms polar_sub
#print axioms polar_eval
#print axioms polar_point_form
#print axioms polar_prepared
#print axioms polar_frozen

end ZwsAudit.PrimeMark
end
