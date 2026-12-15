import ZwsCheckPrimeMarkMovingTransfer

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

def Limited (S : Basket) (z : ℕ) :=
  S.card ≤ z ∧ ∀ V ∈ S, modulus V ∈ Icc 1 z

lemma limit_gate (hy : 4 ≤ cut n i) (hs : (h+4)*2^k ≤ 2^i) :
    Limited (gate (cut n i) h) (cut n k) := by
  let S := gate (cut n i) h
  have hh (U) (hu : U ∈ S) : ∀ q ∈ U, Nat.Prime q :=
    fun q hq => prime_at _ q ((gate_ok hy h).sub hu hq)
  have ht (U) (hu : U ∈ S) : modulus U ∈ Icc 1 (cut n k) := by
    have hv : modulus U ^ (2^k) ≤ n := by
      have hx : modulus U ≤ (cut n i)^U.card := by
        unfold modulus
        rw [← prod_const]
        exact Finset.prod_le_prod fun q hq =>
          (mem_Icc.mp (mem_filter.mp ((gate_ok hy h).sub hu hq)).1).2
      refine (Nat.pow_le_pow_left hx _).trans ?_
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by omega : 1 ≤ cut n i)
        ((Nat.mul_le_mul_right _ (gate_card hu)).trans hs)).trans (brackets n i).1
    exact mem_Icc.mpr ⟨mod_pos (hh U hu),Nat.le_of_lt_succ (lt_of_not_ge fun hu' =>
      (brackets n k).2.not_ge ((Nat.pow_le_pow_left hu' _).trans hv))⟩
  refine ⟨?_,ht⟩
  have hu : S.card ≤ (Icc 1 (cut n k)).card := by
    refine card_le_card_of_injOn modulus (fun U hs => ht U hs) ?_
    exact fun U hU V hV he => mod_inj (hh U hU) (hh V hV) he
  rw [Nat.card_Icc] at hu
  change S.card ≤ _
  omega

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

lemma bounded_column (hb : Limited A (cut n k))
    (hf : Allowed n i k F) (h : Edges n a b (standard n) L T) (hv : v ∈ F) :
    |column n a b (standard n) A v| ≤ (cut n k:ℝ)^2 * (L+T) := by
  rw [unfold_column]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hc := h.nn
  have ht := h.nonneg
  have hx : (A.card : ℝ) ≤ cut n k := Nat.cast_le.mpr hb.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx 2) (by positivity : 0 ≤ L+T))
  rw [sq,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun S hS => (abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun V hV =>
    atom_price h hf hv (hb.2 _ hS) (hb.2 _ hV)

theorem bounded_cost (hb : Limited A (cut n k))
    (hf : Allowed n i k F) (hw : disk F w) (h : Edges n a b (standard n) L T) :
    |roughTest F w n a b A| ≤ F.card * ((cut n k:ℝ)^2 * (L+T)) := by
  rw [unfold_test,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v hv => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw _ hv)).trans
    (bounded_column hb hf h hv)

#print axioms limit_gate
#print axioms bounded_column
#print axioms bounded_cost

end ZwsAudit.PrimeMark
end
