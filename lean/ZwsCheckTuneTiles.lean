import ZwsCheckTuneChoose

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma len_full (n : ℕ) : length (start n) (stop n) ≤ n := by
  rw [length,Nat.card_Ioc]
  exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans (by unfold stop; omega))

lemma length_sum {F : Tiles} (h : Windows.Layout n F) :
    ∑ w ∈ F, length w.1 w.2 ≤ (n:ℝ) := by
  have he := h.pack (f:=fun _ => 1) (fun _ => zero_le_one)
  simpa only [length,sum_const,nsmul_eq_mul,mul_one] using he.trans (by
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact len_full n)

def capacity (n j Q : ℕ) (ε : ℝ) :=
  (n:ℝ)^ε * (j * (√(n:ℝ) * Q) + (n:ℝ) / Q)

def deviation (n Q : ℕ) (F : Tiles) :=
  ∑ w ∈ F, |exactPairs n w.1 w.2 - signed n w.1 w.2 Q|

theorem allocate {F : Tiles} (h : Windows.Layout n F) (hj : F.card ≤ j)
    (he : ∀ a b, Piece n a b → |exactPairs n a b - signed n a b Q| ≤ loss n Q a b ε) :
    deviation n Q F ≤ capacity n j Q ε := by
  refine (sum_le_sum (fun w hw => he _ _ (h.law.1 w hw))).trans ?_
  simp only [loss,capacity,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div]
  rw [mul_left_comm (√(n:ℝ)) (F.card:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity : 0 ≤ √(n:ℝ) * Q))
    (div_le_div_of_nonneg_right (length_sum h) (Nat.cast_nonneg Q))) (by positivity)

lemma RangeOK.first (h : RangeOK n j) :
    (j:ℝ) * (√(n:ℝ) * optimum n j) ≤ fourth n ^ 3 * √(j:ℝ) := by
  calc
    _ = (optimum n j:ℝ) * √(j:ℝ) * (fourth n ^ 2 * √(j:ℝ)) := by
      rw [fourth_sq]
      linear_combination -√(n:ℝ) * optimum n j * Real.sq_sqrt (Nat.cast_nonneg j : (0:ℝ) ≤ j)
    _ ≤ fourth n * (fourth n ^ 2 * √(j:ℝ)) :=
      mul_le_mul_of_nonneg_right h.upper (by positivity)
    _ = _ := by ring

lemma RangeOK.second (h : RangeOK n j) :
    (n:ℝ) / optimum n j ≤ 2 * (fourth n ^ 3 * √(j:ℝ)) := by
  have hq := h.lower
  have hn := fourth_ge h.big
  rw [div_le_iff₀ (by positivity : (0:ℝ)<optimum n j)]
  calc
    _ = fourth n ^ 3 * fourth n := by rw [← pow_succ, fourth_four]
    _ ≤ fourth n ^ 3 * (2 * optimum n j * √(j:ℝ)) :=
      mul_le_mul_of_nonneg_left h.twice (pow_nonneg (by linarith) _)
    _ = _ := by ring

lemma RangeOK.optimal (h : RangeOK n j) (ε : ℝ) :
    capacity n j (optimum n j) ε ≤ (n:ℝ)^ε * (3 * (fourth n ^ 3 * √(j:ℝ))) :=
  mul_le_mul_of_nonneg_left (by linarith only [h.first,h.second]) (by positivity)

#print axioms length_sum
#print axioms allocate
#print axioms RangeOK.optimal

end ZwsAudit.Tune
end
