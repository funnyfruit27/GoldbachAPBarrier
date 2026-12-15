import ZwsCheckStripUnion

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def room (i : ℕ) := 26 * ((2:ℝ)^(i+1))^2

lemma room_pos (i : ℕ) : 0 < room i := by unfold room;positivity

lemma scaled (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ cut n i) :
    Twins.scale n (cut n i) * log n ^ 2 ≤ room i * capacityAt n := by
  have ht := capacity_nonneg hn ev
  have hu := log_ratio (show 1 ≤ n by omega) hz
  have hx := pow_le_pow_left₀ (div_nonneg (log_nn _) (log_nn _)) hu 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (show 0 ≤ 26 * capacityAt n by positivity)
    |>.trans_eq (show 26*capacityAt n*((2:ℝ)^(i+1))^2 = room i * capacityAt n by unfold room;ring))
  rw [Twins.scale,capacityAt,div_pow]
  exact le_of_eq (by ring)

lemma sample_price (hi : 4 ≤ i) (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ cut n i)
    (hg : ∀ p ∈ U, Twins.both n (cut n i) p) :
    U.card * log n ^ 2 ≤ room i * capacityAt n := by
  have h1 := discount hn ev hz (mature hi hz) hg (by decide : 1 ≤ 1) (by simpa using (show 1 ≤ n by omega))
  simp only [one_dvd,filter_true,Nat.cast_one,div_one] at h1
  exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans (scaled hn ev hz)

lemma std_cut (n : ℕ) : standard n = cut n 2 := by
  have he : fourth n = (n:ℝ)^(1/((2:ℝ)^2):ℝ) := by
    rw [fourth,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [standard,optimum,Nat.cast_one,Real.sqrt_one,div_one,he,cut_as_power]

lemma standard_square (hj : 2 ≤ j) (n : ℕ) : (standard n * cut n j)^2 ≤ n := by
  rw [std_cut]
  have h := Nat.mul_le_mul_left (cut n 2) (cut_dec n hj : cut n j ≤ cut n 2)
  refine (Nat.pow_le_pow_left h 2).trans ?_
  rw [← sq,← pow_mul]
  exact (brackets n 2).1

#print axioms sample_price
#print axioms standard_square

end ZwsAudit.Strip
end
