import ZwsCheckPrimeMarkPolarBox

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

def polarMixed (n D E p : ℕ) := (shortForm n D p).dual (roughForm n E p) 0
def polarGram (n D E p : ℕ) := (roughForm n D p).dual (roughForm n E p) 0

lemma polar_mean_difference (hd : D ≤ 8*standard n) (p : ℕ) :
    polarMean n D E p = log p * (shortForm n (8*standard n) p).dual (roughForm n E p) 0
      - log p * polarMixed n D E p := by
  have hh : Icc 1 (8*standard n) \ Icc 1 D = Ioc D (8*standard n) := by
    ext d
    rw [Finset.mem_sdiff,mem_Icc,mem_Icc,mem_Ioc]
    omega
  rw [polarMixed,← mul_sub,← DivForm.pair_avg,← DivForm.pair_avg]
  simp only [polarMean,polarForm,polarBox,shortForm,maskForm,roughForm,DivForm.avg,
    DivForm.pair,DivForm.single,id_eq,sum_product]
  rw [← sum_sdiff (Icc_subset_Icc_right hd),hh,add_sub_cancel_right,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun u _ => by rw [latticeWeight,latticeMod]; ring

theorem polar_exact_mean (hw : RamWindow n D) (hu : RamWindow n E) (hl : 1 ≤ log p) :
    polarMean n D E p = 1 - log p * polarMixed n D E p := by
  have hn : (roughForm n E p).within (standard n) :=
    fun _ h => (rough_within n E p _ h).trans hu.valid
  rw [polar_mean_difference (hw.dsmall.trans (by omega)),full_projection hl hn,rough_unit hu]

local notation "τ" => Rougher.tau

lemma polar_rare (hw : RamWindow n D) (he : RamWindow n E) (hl : 1 ≤ log n) (p : ℕ)
    (ht : dilation n ≤ n) :
    dilation n * |polarMixed n D E p - polarGram n D E p| ≤ 16 * ramEnv n ^ 41 := by
  let F := shortForm n D p
  let B := roughForm n D p
  let A := roughForm n E p
  have ha : Brief n A := rough_brief he p
  have hf : Brief n F := short_brief hw p
  have hb : Brief n B := rough_brief hw p
  rw [polarMixed,polarGram,← DivForm.pair_avg,← DivForm.pair_avg]
  refine rare_compare (hf.product ha hl) (hb.product ha hl) (by have := hw.large;omega) ht ?_
  intro r hr
  have h1 := tau_nn r
  have h2 := ram_fee_nn n
  by_cases hs : num r ≤ sweepDepth n
  · have hg : B.evalAt r = F.evalAt r * (if beyond (tunedCut n) r then 1 else 0) := by
      rw [show B = F.pair (maskForm n) from rfl,DivForm.pair_eval,mask_value hw.zpos,
        binomial_small hr hs]
    have hg' : A.evalAt r = (shortForm n E p).evalAt r * (if beyond (tunedCut n) r then 1 else 0) := by
      rw [show A = (shortForm n E p).pair (maskForm n) from rfl,DivForm.pair_eval,
        mask_value hw.zpos,binomial_small hr hs]
    rw [DivForm.pair_eval,DivForm.pair_eval,hg,hg']
    have hh : (0:ℝ) ≤ 2 * ramFee n * τ r ^ 5 := by positivity
    by_cases hu : beyond (tunedCut n) r <;> simpa [hu,F] using hh
  have htau : dilation n ≤ τ r :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (lt_of_not_ge hs).le).trans (omega_tau hr)
  have hc := (abs_sub ((F.pair A).evalAt r) ((B.pair A).evalAt r)).trans
    (add_le_add (hf.point ha hl hr) (hb.point ha hl hr))
  exact (mul_le_mul htau hc (abs_nonneg _) h1).trans_eq (by ring)

#print axioms polar_mean_difference
#print axioms polar_exact_mean
#print axioms polar_rare

end ZwsAudit.PrimeMark
end
