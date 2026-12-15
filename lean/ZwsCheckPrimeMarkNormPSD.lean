import ZwsCheckPrimeMarkNormProject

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

variable {ι κ : Type} {P : DivForm ι} {R : DivForm κ}

lemma ram_zero (hq : 0 < q) : Tune.ram 0 q = (q.totient:ℝ) := by
  rw [← Tune.ram_eq 0 hq]
  have hh : ∀ i > 0, ∑ d ∈ i.divisors, (d.totient:ℝ) = Tune.hits 0 i := by
    intro i _
    simp only [← Nat.cast_sum,Nat.sum_totient,Tune.hits,dvd_zero,ite_true]
  exact Tune.invert.mp hh q hq

lemma DivForm.gram_bound (hp : P.within X) (hr : R.within X) (t : ℝ) :
    2*t*P.dual R 0 ≤ P.dual P 0 + t^2*R.dual R 0 := by
  rw [DivForm.diagonal hp,DivForm.diagonal hp,DivForm.diagonal hr,DivForm.biprod,
    DivForm.biprod,DivForm.biprod,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [ram_zero (mem_Icc.mp hq).1]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient)
    (sq_nonneg (P.modeAt q - t*R.modeAt q))]

theorem selberg_minimum (hx : 1 ≤ X) (hr : R.within X) :
    R.evalAt 1 ^ 2 ≤ levelSum X * R.dual R 0 := by
  have hd := level_pos hx
  by_cases h : R.evalAt 1 = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0)]
    refine mul_nonneg hd.le ?_
    have h0 := DivForm.gram_bound hr hr 0
    simpa only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] using h0
  have hy : (selbergBlock X).within X := DivForm.single_within X _
  have hb := DivForm.gram_bound hy hr (levelSum X / R.evalAt 1)
  rw [selberg_projection hr,selberg_size hx] at hb
  rw [mul_assoc,div_mul_cancel₀ _ h,div_pow,div_mul_eq_mul_div,
    ← sub_le_iff_le_add',le_div_iff₀ (sq_pos_of_ne_zero h)] at hb
  apply le_of_mul_le_mul_left _ hd
  linarith only [hb]

#print axioms ram_zero
#print axioms DivForm.gram_bound
#print axioms selberg_minimum

end ZwsAudit.PrimeMark
end
