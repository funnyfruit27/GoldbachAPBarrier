import ZwsCheckPrimeMarkExtendPayment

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

def axisSet (D : ℕ) := (Icc 1 D).filter fun r => r=1 ∨ Nat.Prime r
def longGrid (D E K : ℕ) := axisSet D ×ˢ outerPrimes (K^6) E

structure LongBox (n D E K : ℕ) : Prop where
  pos : 1 ≤ K
  low : D*K^4 ≤ standard n
  high : E*K^4 ≤ standard n ^ 2

lemma LongBox.span {w' : ℕ} (hb : LongBox n D E K) (hv : v ∈ longGrid D E K)
    (hu : u ∈ Icc 1 K) (hw : w' ∈ Icc 1 K) :
    Span (standard n) K v.1 v.2 (v.1.lcm u) (v.2.lcm w') := by
  obtain ⟨ha,ht⟩ := mem_product.mp hv
  obtain ⟨hl,hr⟩ := mem_filter.mp ha
  obtain ⟨_,hh,hp⟩ := mem_filter.mp ht
  obtain ⟨h1,h2⟩ := mem_Icc.mp hl
  have hk : K ≤ K^6 := by simpa using Nat.pow_le_pow_right hb.pos (by decide : 1 ≤ 6)
  exact ⟨hr,hp,hk.trans_lt hh,(Nat.mul_le_mul h2
      (Nat.pow_le_pow_right hb.pos (by decide : 2 ≤ 4))).trans hb.low,
    ⟨Nat.lcm_pos h1 (mem_Icc.mp hu).1,Nat.dvd_lcm_left ..,u,hu,Nat.lcm_dvd_mul ..⟩,
    ⟨Nat.lcm_pos hp.pos (mem_Icc.mp hw).1,Nat.dvd_lcm_left ..,w',hw,Nat.lcm_dvd_mul ..⟩⟩

lemma atom_long (h : Ready n (standard n) C T) (hw : Piece n a b)
    (hg : LongBox n D E K) (hv : v ∈ longGrid D E K)
    (hu : modulus U ∈ Icc 1 K) (ht : modulus V ∈ Icc 1 K) :
    |atomAt n a b (standard n) v U V| ≤ fullPrice n (standard n) K v.1 v.2 C := by
  have hh := (mem_Icc.mp (mem_filter.mp (mem_product.mp hv).2).1).2
  have hk : K ≤ K^4 := by simpa using Nat.pow_le_pow_right hg.pos (by decide : 1 ≤ 4)
  simp only [atomAt,Twins.parity,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact large_bound h hw (hg.span hv hu ht)
    ((Nat.mul_le_mul hh hk).trans (hg.high.trans (standard_sq_small h)))

lemma column_long (h : Ready n (standard n) C T) (hw : Piece n a b)
    (hg : LongBox n D E K) (hb : Limited A K) (hv : v ∈ longGrid D E K) :
    |column n a b (standard n) A v| ≤ (K:ℝ)^2 * fullPrice n (standard n) K v.1 v.2 C := by
  rw [unfold_column]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hx : (A.card : ℝ) ≤ K := Nat.cast_le.mpr hb.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx 2) (full_nn _ _ _ _ _ h.ap.1.le))
  rw [sq,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun S hS => (abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun V hV => atom_long h hw hg hv (hb.2 _ hS) (hb.2 _ hV)

theorem cost_long (h : Ready n (standard n) C T) (hw : Piece n a b)
    (hc : Economy n K C) (hg : LongBox n D E K) (hb : Limited A K)
    (hf : F ⊆ longGrid D E K) (ht : disk F w) :
    |roughTest F w n a b A| ≤ 8*(n:ℝ)/K := by
  rw [unfold_test]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (gross_payment h hc hg.low hg.high))
  have hs : F ⊆ Icc 1 D ×ˢ outerPrimes (K^6) E := fun v hv =>
    mem_product.mpr ⟨(mem_filter.mp (mem_product.mp (hf hv)).1).1,(mem_product.mp (hf hv)).2⟩
  unfold gross
  rw [← sum_product' (f:=fun r q => fullPrice n (standard n) K r q C),mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hs
    (fun v _ _ => mul_nonneg (sq_nonneg _) (full_nn _ _ _ _ _ h.ap.1.le)))
  intro v hv
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ht _ hv)).trans (column_long h hw hg hb (hf hv))

#print axioms LongBox
#print axioms atom_long
#print axioms column_long
#print axioms cost_long

end ZwsAudit.PrimeMark
end
