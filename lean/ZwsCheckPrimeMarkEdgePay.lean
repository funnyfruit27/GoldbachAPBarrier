import ZwsCheckPrimeMarkEdgeGross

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

variable {w : ℕ × ℕ → ℝ}

lemma mark_split (hl : 0 < L) (B j s t : ℕ) (v : ℕ × ℕ) :
    L^B * markWeight s t v ≤ L^(B+B+j) + markWeight (s+s) (t+t) v / L^j := by
  have hh : markWeight (s+s) (t+t) v = markWeight s t v ^ 2 := by
    simp only [markWeight,pow_add]
    ring
  rw [hh,add_comm (L^(B+B+j)),← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < L^j),pow_add,pow_add]
  nlinarith only [sq_nonneg (L^B*L^j - markWeight s t v),sq_nonneg (markWeight s t v),
    sq_nonneg (L^B*L^j)]

lemma large_price (hl : 0 < log n) (j : ℕ)
    (hw : ∀ v ∈ focusBox D E, |w v| ≤ log n ^ B * markWeight s t v) (a b : ℕ) :
    |∑ p ∈ tunedSet n a b, boxProbe n D E w p| ≤
      log n ^ (B+B+j) * divisorCost n a b D E +
      markGross n (s+s) (t+t) (focusBox D E) (tunedSet n a b) / log n ^ j := by
  simp only [boxProbe,testAt,sum_mul,divisorCost,Sweep.variation,mul_assoc,markGross]
  rw [sum_comm,mul_sum,sum_div,← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v hv => ?_)
  rw [← mul_sum,abs_mul]
  refine (mul_le_mul_of_nonneg_right ((hw v hv).trans (mark_split hl B j s t v))
    (abs_nonneg _)).trans_eq ?_
  ring

lemma gross_price (hn : 4096 ≤ n) (hl : 1 ≤ log n) (ev : Even n) (hw : Piece n a b)
    (s t A : ℕ) (F : Finset (ℕ × ℕ)) :
    let j := 4+2^(s+2+(t+1))
    markGross n s t F (tunedSet n a b) / log n ^ (A+1+j) ≤
      (132*logScale^j) * logUnit n (A+1) := by
  intro j
  have hu : tunedSet n a b ⊆ Ioo 0 n := fun p hp =>
    mem_Ioo.mpr ⟨(tunedInfo hn hw hp).1,(tunedInfo hn hw hp).2.1⟩
  have h1 := gross_moment hn hu s t F
  have h2 : (n:ℝ) ≤ capacityAt n :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge (by omega) ev)
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 132))
    (pow_le_pow_left₀ (env_nn n) (env_compare hl) j) (pow_nonneg (env_nn n) _)
      (mul_nonneg (by norm_num) ((Nat.cast_nonneg n).trans h2))
  refine (div_le_div_of_nonneg_right (h1.trans h3) (by have := log_nn n;positivity)).trans_eq ?_
  have hlog : 0 < log n := by linarith
  rw [logUnit,pow_add _ (A+1) j,mul_pow]
  field_simp

#print axioms mark_split
#print axioms large_price
#print axioms gross_price

end ZwsAudit.PrimeMark
end
