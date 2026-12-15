import ZwsCheckPrimeMarkExtendTilt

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

lemma focus_inc (hd : d ≤ D) (he : e ≤ E) : focusBox d e ⊆ focusBox D E := by
  intro v hv
  obtain ⟨hh,ht⟩ := mem_erase.mp hv
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  exact mem_erase.mpr ⟨hh,mem_product.mpr ⟨Icc_subset_Icc le_rfl hd ha,
    Icc_subset_Icc le_rfl he hb⟩⟩

lemma large_cost (hn : 4096 ≤ n) (hw : Piece n a b) (hd : 1 ≤ D) (he : 1 ≤ E)
    (h0 : |errorAt n a b - ∑ p ∈ tunedSet n a b, signedValue n p| ≤ C)
    (hc : ∀ (l r : Bool) F, F ⊆ focusBox D E → broadBound n (markedPart l r F n) C) :
    |errorAt n a b - largeFactorSum n a b D E| ≤ 4*C := by
  have h1 := hc true false (focusBox D 1) (focus_inc le_rfl he) a b hw
  have h2 := hc false true (focusBox 1 E) (focus_inc hd le_rfl) a b hw
  have h3 := hc true true (focusBox D E) (Subset.refl _) a b hw
  unfold largeFactorSum
  rw [sum_congr rfl (fun _ h => large_split hn hw h D E)]
  simp only [sum_sub_distrib,sum_add_distrib]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h0,abs_le.mp h1,abs_le.mp h2,abs_le.mp h3]

lemma Extended.reduce (h : Extended n D E K) (hd : d ≤ D) (he : e ≤ E) :
    Extended n d e K :=
  ⟨h.1,(Nat.mul_le_mul_right _ hd).trans h.2.1,(Nat.mul_le_mul_right _ he).trans h.2.2⟩

theorem large_transfer (g : Global) (ha : α < 1/4) (hb : β < 1/2) (A : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 ⌊(n:ℝ)^α⌋₊, ∀ E ∈ Icc 1 ⌊(n:ℝ)^β⌋₊,
      ∀ a b, Piece n a b → |errorAt n a b - largeFactorSum n a b D E| ≤ ε * logUnit n A := by
  have hu : 0 < ε/4 := by positivity
  obtain ⟨k,hk⟩ := extended_exists ha hb
  filter_upwards [rectangular_rate g k A hu,uniform_clean g A hu,hk,
    test_exists 1 A,eventually_ge_atTop 4096] with n hh ht he hv hn ev D hd E hy a b hw
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  obtain ⟨h3,h4⟩ := mem_Icc.mp hy
  exact (large_cost hn hw h1 h3 (ht ev _ _ hv.1 a b hw) (hh ev _ _ (he.reduce h2 h4))).trans_eq
    (by ring)

theorem large_absolute (g : Global) (ha : α < 1/4) (hb : β < 1/2) (A : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 ⌊(n:ℝ)^α⌋₊, ∀ E ∈ Icc 1 ⌊(n:ℝ)^β⌋₊,
      ∀ a b, Piece n a b → |exactPairs n a b - (opportunity n a b + largeFactorSum n a b D E)| ≤
        ε * ((n:ℝ) / log n ^ A) := by
  obtain ⟨c,hc,h⟩ := Deletion.sigma_bound
  filter_upwards [large_transfer g ha hb (A+1) (mul_pos hε hc),h,
    logNatTop.eventually (eventually_gt_atTop 0)] with n hv hl hL ev D hd E he a b hw
  have hu : c*sigma n ≤ log n := (hl ev).trans (Real.log_le_self hL.le)
  rw [← sub_sub]
  refine (hv ev D hd E he a b hw).trans ?_
  rw [logUnit,pow_succ,capacityAt,div_mul_eq_div_div,← mul_div_assoc,div_le_iff₀ hL,
    ← mul_div_assoc,← mul_div_assoc ε,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ε*n)]) (by positivity)

#print axioms focus_inc
#print axioms large_cost
#print axioms Extended
#print axioms large_transfer
#print axioms large_absolute

end ZwsAudit.PrimeMark
end
