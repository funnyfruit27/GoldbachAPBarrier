import ZwsCheckPrimeMarkNormRare
import ZwsCheckPrimeMarkNormMean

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
variable {ι κ : Type} {P : DivForm ι} {R : DivForm κ}

structure Brief (n : ℕ) (P : DivForm ι) : Prop where
  length : P.pool.card ≤ standard n
  fee : ∀ i ∈ P.pool, |P.amp i| ≤ 2 * log n ^ 4
  cap : ∀ r : ℕ, 0 < r → |P.evalAt r| ≤ 2 * log n ^ 4 * τ r ^ 2

lemma short_brief (hw : RamWindow n D) (p : ℕ) : Brief n (shortForm n D p) := by
  refine ⟨?_,fun _ hi => local_price hw.price (hw.parts.2 hi) p,?_⟩
  · change (Icc 1 D).card ≤ standard n
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact hw.dsmall
  intro r hr
  refine (frozenSum_cap hw.price hw.parts.2 hr p).trans ?_
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (tau_one hr) (by decide : (2:ℕ) ≠ 0)) (by positivity)

lemma mask_value (hz : 1 ≤ tunedCut n) (r : ℕ) :
    (maskForm n).evalAt r = survivor (sweepDepth n) (tunedCut n) r :=
  binomial_apply hz le_rfl r

lemma rough_brief (hw : RamWindow n D) (p : ℕ) : Brief n (roughForm n D p) := by
  refine ⟨?_,?_,?_⟩
  · change (Icc 1 D ×ˢ Icc 1 (gateCut n)).card ≤ standard n
    rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact hw.valid
  · intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    change |(shortForm n D p).amp z.1 * gateRule n z.2| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((binomial_ok _ _ _).2 _ h2)).trans
      ((short_brief hw p).fee _ h1)
  intro r hr
  rw [roughForm,DivForm.pair_eval,mask_value hw.zpos,abs_mul]
  have ht := tau_nn r
  exact (mul_le_mul (frozenSum_cap hw.price hw.parts.2 hr p) (binomial_cap hr hw.zpos _)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma price_square (hl : 1 ≤ log n) : (2 * log n ^ 4)^2 ≤ ramFee n :=
  (show (2 * log n ^ 4)^2 = 4 * log n ^ 8 by ring).le.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 8 ≤ 9))
      (by norm_num : (0:ℝ) ≤ 4)).trans (ram_fee_log n))

lemma Brief.product (hp : Brief n P) (hr : Brief n R) (hl : 1 ≤ log n) :
    Modest n (P.pair R) := by
  constructor
  · change (P.pool ×ˢ R.pool).card ≤ n
    rw [card_product]
    have h0 : standard n ^ 4 ≤ n := by rw [std_cut]; exact (Twins.brackets n 2).1
    refine (Nat.mul_le_mul hp.length hr.length).trans ?_
    by_cases hz : 1 ≤ standard n
    · rw [← sq]
      exact (Nat.pow_le_pow_right hz (by decide : 2 ≤ 4)).trans h0
    rw [show standard n = 0 by omega,zero_mul];omega
  intro z hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  change |P.amp z.1 * R.amp z.2| ≤ _
  rw [abs_mul]
  exact (mul_le_mul (hp.fee _ ha) (hr.fee _ hb) (abs_nonneg _) (by positivity)).trans
    ((sq _).symm.le.trans (price_square hl))

lemma Brief.point (hp : Brief n P) (hr : Brief n R) (hl : 1 ≤ log n) (ht : 0 < r) :
    |(P.pair R).evalAt r| ≤ ramFee n * τ r ^ 4 := by
  rw [DivForm.pair_eval,abs_mul]
  have hh := tau_nn r
  refine (mul_le_mul (hp.cap r ht) (hr.cap r ht) (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (price_square hl) (by positivity : 0 ≤ τ r^4))
  exact le_of_eq (by ring)

#print axioms short_brief
#print axioms mask_value
#print axioms rough_brief
#print axioms price_square
#print axioms Brief.product
#print axioms Brief.point

end ZwsAudit.PrimeMark
end
