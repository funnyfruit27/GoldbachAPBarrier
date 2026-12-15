import ZwsCheckPrimeMarkMixedSpan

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

variable {v : ℕ × ℕ} {A : Basket} {w : ℕ × ℕ → ℝ} {F : Finset (ℕ × ℕ)}

lemma atom_mixed (h : Ready n (standard n) C T) (hw : Piece n a b)
    (hc : divisorCap n K) (hg : Extended n D E K) (hv : v ∈ mixedGrid D E)
    (hu : modulus U ∈ Icc 1 K) (ht : modulus V ∈ Icc 1 K) :
    |atomAt n a b (standard n) v U V| ≤ mixedFee n (standard n) K v.1 v.2 C := by
  have hh := (mem_Icc.mp (mem_product.mp hv).2).2
  have hk : K ≤ K^4 := by simpa using Nat.pow_le_pow_right hg.1 (by decide : 1 ≤ 4)
  simp only [atomAt,Twins.parity,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact mixed_entry h hw (mixed_span h hg hc hv hu ht)
    ((Nat.mul_le_mul hh hk).trans (hg.2.2.trans (standard_sq_small h)))

lemma column_mixed (h : Ready n (standard n) C T) (hw : Piece n a b)
    (hc : divisorCap n K) (hg : Extended n D E K) (hb : Limited A K) (hv : v ∈ mixedGrid D E) :
    |column n a b (standard n) A v| ≤ (K:ℝ)^2 * mixedFee n (standard n) K v.1 v.2 C := by
  rw [unfold_column]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hx : (A.card : ℝ) ≤ K := Nat.cast_le.mpr hb.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx 2) (mixedFee_nn _ _ _ _ _ h.ap.1.le))
  rw [sq,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun S hS => (abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun V hV => atom_mixed h hw hc hg hv (hb.2 _ hS) (hb.2 _ hV)

theorem cost_mixed (h : Ready n (standard n) C T) (hw : Piece n a b)
    (hh : Economy n K C) (hc : divisorCap n K) (hg : Extended n D E K) (hb : Limited A K)
    (hf : F ⊆ mixedGrid D E) (ht : disk F w) :
    |roughTest F w n a b A| ≤ 8*(n:ℝ)/K := by
  rw [unfold_test]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mixed_payment h hh hc hg))
  have hs : F ⊆ Icc 1 D ×ˢ Icc 1 E := fun v hv =>
    mem_product.mpr ⟨(mem_product.mp (hf hv)).1,Icc_subset_Icc (by decide : 1 ≤ 2) le_rfl (mem_product.mp (hf hv)).2⟩
  unfold mixedGross
  rw [← sum_product' (f:=fun r q => mixedFee n (standard n) K r q C),mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hs
    (fun v _ _ => mul_nonneg (sq_nonneg _) (mixedFee_nn _ _ _ _ _ h.ap.1.le)))
  intro v hv
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ht _ hv)).trans (column_mixed h hw hc hg hb (hf hv))

#print axioms atom_mixed
#print axioms column_mixed
#print axioms cost_mixed

end ZwsAudit.PrimeMark
end
