import ZwsCheckTwinsGrow

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma count_dropped (hn : 4096 ≤ n) (hz : 1 ≤ cut n i) (hw : Piece n a b) :
    (((modest n i a b \ refined n i a b).card):ℝ) ≤ 2 * ((n:ℝ) / cut n i) := by
  have he := discard_repeat hn hz hw
  have hs : refined n i a b ⊆ modest n i a b := filter_subset ..
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  linarith only [he]

lemma drop_bound (hn : 4096 ≤ n) (hl : 1 ≤ log n) (hz : 1 ≤ cut n i)
    (hw : Piece n a b) :
    |total n (modest n i a b) - total n (refined n i a b)| ≤
      2 * ((n:ℝ)/cut n i) * (tariff i * log n ^ 2) := by
  refine (shave (show refined n i a b ⊆ modest n i a b from filter_subset ..) n).trans ?_
  refine (sum_le_sum (fun p hp => at_most hn hl hw (Finset.mem_sdiff.mp hp).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (count_dropped hn hz hw)
    (mul_nonneg (tariff_pos _).le (sq_nonneg _))

theorem repeat_small (i : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      |total n (modest n i a b) - total n (refined n i a b)| ≤ ε * capacityAt n := by
  filter_upwards [cut_large i 2 (2*tariff i/ε),cut_large i 0 1,
    eventually_ge_atTop 4096,logNatTop.eventually (eventually_ge_atTop 1)]
    with n hh hz hn hl ev a b hw
  rw [pow_zero,one_mul] at hz
  have hp : 0 < (cut n i:ℝ) := zero_lt_one.trans_le hz
  have hx : (n:ℝ) ≤ capacityAt n :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge (by omega) ev)
  refine (drop_bound (i:=i) hn hl (by exact_mod_cast hz) hw).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx he.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hh
  field_simp
  linarith only [hh]

#print axioms drop_bound
#print axioms repeat_small

end ZwsAudit.Twins
end
