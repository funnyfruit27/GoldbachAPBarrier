import ZwsCheckPrimeMarkLawFrechet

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

lemma MarkLaw.atomBounds (w : MarkLaw n M L T) (hl : 0 < L*unitFraction M)
    (ht : 0 < T*unitFraction M) (x : ZMod M) :
    w.mass x true true ∈ Set.Icc
      (bottomJoin (L*unitFraction M) (T*unitFraction M) *
        (markChance L x * markChance T ((n:ZMod M)-x)))
      (topJoin (L*unitFraction M) (T*unitFraction M) *
        (markChance L x * markChance T ((n:ZMod M)-x))) := by
  have hb := w.box x
  unfold markChance at hb ⊢
  by_cases hx : IsUnit x
  · by_cases hy : IsUnit ((n:ZMod M)-x)
    · simp only [hx,hy,ite_true,Set.mem_Icc,← mul_inv] at hb ⊢
      rw [le_mul_inv_iff₀ (mul_pos hl ht),mul_inv_le_iff₀ (mul_pos hl ht)]
      exact (inv_segments hl ht).mp hb
    simp only [hy,ite_false,mul_zero,Set.mem_Icc] at hb ⊢
    exact ⟨hb.1,hb.2.2.1⟩
  simp only [hx,ite_false,zero_mul,mul_zero,Set.mem_Icc] at hb ⊢
  exact ⟨hb.1,hb.2.1⟩

lemma realise_atom (hl : 1 ≤ L*unitFraction M) (ht : 1 ≤ T*unitFraction M)
    (hc : C ∈ Set.Icc (bottomJoin (L*unitFraction M) (T*unitFraction M))
      (topJoin (L*unitFraction M) (T*unitFraction M))) (x y : ZMod M) :
    let z := C * (markChance L x * markChance T y)
    0 ≤ z ∧ z ≤ markChance L x ∧ z ≤ markChance T y ∧
      markChance L x + markChance T y ≤ 1+z := by
  have hu := zero_lt_one.trans_le hl
  have hv := zero_lt_one.trans_le ht
  unfold markChance
  by_cases hx : IsUnit x
  · by_cases hy : IsUnit y
    · simp only [hx,hy,ite_true,← mul_inv]
      rw [inv_segments hu hv,inv_mul_cancel_right₀ (mul_pos hu hv).ne']
      exact hc
    simpa [hx,hy] using And.intro (inv_nonneg.mpr hu.le) (inv_le_one_of_one_le₀ hl)
  by_cases hy : IsUnit y
  · simpa [hx,hy] using And.intro (inv_nonneg.mpr hv.le) (inv_le_one_of_one_le₀ ht)
  simp [hx,hy]

#print axioms MarkLaw.atomBounds
#print axioms realise_atom

end ZwsAudit.PrimeMark
end
