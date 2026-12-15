import ZwsCheckPrimeMarkLawAtom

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

variable [NeZero M]

lemma scaled_total (n : ℕ) (hl : 0 < L) (ht : 0 < T) (M : ℕ) [NeZero M] (C : ℝ) :
    (∑ x : ZMod M, C * (markChance L x * markChance T ((n:ZMod M)-x)) * (L*T))/(M:ℝ) =
      C * pairFactor n M := by
  have h0 := fraction_pos (NeZero.pos M)
  simp only [scaled_chance hl ht,← mul_sum]
  rw [mul_div_assoc,joint_flags,pairFactor]
  field_simp

theorem MarkLaw.range (w : MarkLaw n M L T) (hl : 0 < L) (ht : 0 < T) :
    w.jointMass ∈ Set.Icc
      (bottomJoin (L*unitFraction M) (T*unitFraction M) * pairFactor n M)
      (topJoin (L*unitFraction M) (T*unitFraction M) * pairFactor n M) := by
  have h0 := fraction_pos (NeZero.pos M)
  have hh := w.atomBounds (mul_pos hl h0) (mul_pos ht h0)
  rw [MarkLaw.joint_expand,← scaled_total n hl ht M,← scaled_total n hl ht M]
  exact ⟨div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hh x).1 (mul_pos hl ht).le)
    (Nat.cast_nonneg _),div_le_div_of_nonneg_right
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hh x).2 (mul_pos hl ht).le)
    (Nat.cast_nonneg _)⟩

theorem law_sharp (ev : Even n) (hl : 1 ≤ L*unitFraction M) (ht : 1 ≤ T*unitFraction M)
    (Z : ℝ) :
    (∃ w : MarkLaw n M L T, w.jointMass = Z) ↔ Z ∈ Set.Icc
      (bottomJoin (L*unitFraction M) (T*unitFraction M) * pairFactor n M)
      (topJoin (L*unitFraction M) (T*unitFraction M) * pairFactor n M) := by
  have h0 := fraction_pos (NeZero.pos M)
  have H := pos_of_mul_pos_left (zero_lt_one.trans_le hl) h0.le
  have H' := pos_of_mul_pos_left (zero_lt_one.trans_le ht) h0.le
  constructor
  · rintro ⟨w,rfl⟩
    exact w.range H H'
  intro hz
  have hf := factor_pos ev (NeZero.pos M)
  let C := Z / pairFactor n M
  have hc : C ∈ Set.Icc (bottomJoin (L*unitFraction M) (T*unitFraction M))
      (topJoin (L*unitFraction M) (T*unitFraction M)) :=
    ⟨(le_div_iff₀ hf).mpr hz.1,(div_le_iff₀ hf).mpr hz.2⟩
  refine ⟨markBy n M L T (fun x => C * (markChance L x * markChance T ((n:ZMod M)-x)))
    (fun x => realise_atom hl ht hc x _),?_⟩
  rw [MarkLaw.joint_expand]
  exact (scaled_total n H H' M C).trans (div_mul_cancel₀ _ hf.ne')

#print axioms scaled_total
#print axioms MarkLaw.range
#print axioms law_sharp

end ZwsAudit.PrimeMark
end
