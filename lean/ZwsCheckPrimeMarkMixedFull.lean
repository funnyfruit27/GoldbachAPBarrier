import ZwsCheckPrimeMarkMixedTest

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

lemma divide_grid (hk : Extended n D E K) (f : ℕ × ℕ → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ v ∈ focusBox D E, f v ≤
      (∑ v ∈ family (standard n / K^5), f v) + ∑ v ∈ mixedGrid D E, f v := by
  rw [← sum_filter_add_sum_filter_not (focusBox D E) (fun v => v.2 ≤ 1)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hf v)
    (sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hf v)
  · intro v hv
    obtain ⟨hp,hq⟩ := mem_filter.mp hv
    have hh := family_iff.mp (in_focus (show D*E ≤ D*E from le_rfl) hp)
    have hx := (mem_Icc.mp (mem_product.mp (mem_erase.mp hp).2).1).2
    refine family_iff.mpr ⟨hh.1,(Nat.le_div_iff_mul_le (Nat.pow_pos hk.1)).mpr ?_⟩
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hq)).trans ?_
    rw [mul_one]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk.1 (by decide : 5 ≤ 11))).trans hk.2.1
  intro v hv
  obtain ⟨hp,hq⟩ := mem_filter.mp hv
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_erase.mp hp).2
  exact mem_product.mpr ⟨hl,mem_Icc.mpr ⟨lt_of_not_ge hq,(mem_Icc.mp hr).2⟩⟩

def divisorCost (n a b D E : ℕ) :=
  Sweep.variation (focusBox D E) n (tunedSet n a b) (signedValue n)

theorem mixed_rectangle (g : Global) (k A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D E, Extended n D E (cut n k) →
    ∀ a b, Piece n a b → divisorCost n a b D E ≤ ε * logUnit n A := by
  filter_upwards [mixed_variation g k A (half_pos he),moving_variation g k A (half_pos he),
    broad_family k,test_exists k A] with n ht hu hf hv ev D E hg a b hw
  have hh := hu ev _ _ hv a b hw _ (hf _)
  rw [← discard_invalid] at hh
  exact (divide_grid hg _ (fun v => abs_nonneg
    (∑ p ∈ tunedSet n a b, Sweep.flag n p v * signedValue n p))).trans
      ((add_le_add hh (ht ev D E hg a b hw)).trans_eq (by ring))

theorem divisor_rectangle (g : Global) (ha : α < 1/4) (hb : β < 1/2) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      divisorCost n a b ⌊(n:ℝ)^α⌋₊ ⌊(n:ℝ)^β⌋₊ ≤ ε * logUnit n A := by
  obtain ⟨k,hk⟩ := extended_exists ha hb
  filter_upwards [hk,mixed_rectangle g k A he] with n hh hr ev
  exact hr ev _ _ hh

#print axioms divide_grid
#print axioms mixed_rectangle
#print axioms divisor_rectangle

end ZwsAudit.PrimeMark
end
