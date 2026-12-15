import ZwsCheckPrimeMarkDuoTarget
import ZwsCheckPrimeMarkDuoPool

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

lemma square_gains (hp : 1 ≤ log p) (hh : p ≤ n) (hd : D ≤ 8*standard n)
    (ht : ¬ onEdge (standard n) D p)
    (hx : Tune.profile (standard n) p ≤ -(log n/4)) :
    log n/16 ≤ squareX n D p := by
  have h1 : 0 < log p := by linarith
  have h2 : 0 ≤ log n := log_nn n
  have h3 := log_order hh
  have hv := pow_le_pow_left₀ (div_nonneg h2 (by norm_num))
    (show log n/4 ≤ -Tune.profile (standard n) p by linarith) 2
  rw [neg_sq] at hv
  rw [squareX,lean_ratio hp,away_profile hd ht,div_pow,
    show log p * (Tune.profile (standard n) p ^ 2 / log p^2) =
      Tune.profile (standard n) p ^ 2 / log p by field_simp,le_div_iff₀ h1]
  linarith only [hv,mul_le_mul_of_nonneg_left h3 h2]

theorem old_reversed :
    ∀ᶠ n : ℕ in atTop, ∀ y, 10 ≤ y → ∀ p ∈ ProductBox.picked y n,
      ∀ D ∈ Icc (powerAt n (1/5)) (8*standard n),
        log n/16 ≤ squareX n D p ∧ lapseX n D p = 0 := by
  filter_upwards [old_profile,dyad_grows.eventually (eventually_ge_atTop 14),
    eventually_ge_atTop 4096] with n ht hs hn y hy p hp D hd
  obtain ⟨hx,_,hc,h,_⟩ := ProductBox.pair_info hy hp
  have hu := (tunedInfo hn (full n) (old_inside hs hy hp)).2.2.1
  have hh := pool_no_edge hy h hx (mem_Icc.mp hd).1
  exact ⟨square_gains hu hc.2.1.le (mem_Icc.mp hd).2 hh (ht y hy p hp),
    lapse_support (mem_Icc.mp hd).2 hu hh⟩

theorem old_surplus :
    ∀ᶠ n : ℕ in atTop, ∀ y, 10 ≤ y →
      ∀ D ∈ Icc (powerAt n (1/5)) (8*standard n),
      ∀ H ∈ Icc (powerAt n (1/5)) (8*standard n),
      (ProductBox.picked y n).card * log n^2 / 256 ≤ duoBase n D H := by
  filter_upwards [old_reversed,dyad_grows.eventually (eventually_ge_atTop 14)]
    with n ht hs y hy D hd H hH
  have hh : (ProductBox.picked y n).card * log n^2 / 256 =
      ∑ _ ∈ ProductBox.picked y n, log n/16 * (log n/16) := by
    rw [sum_const,nsmul_eq_mul]; ring
  rw [hh,duoBase,joint]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (old_inside hs hy)
    (fun p _ _ => mul_nonneg (square_nn n D p) (square_nn n H (n-p))))
  exact sum_le_sum fun p hp => mul_le_mul (ht y hy p hp D hd).1
    (ht y hy (n-p) (ProductBox.opposite hy hp) H hH).1
    (div_nonneg (log_nn _) (by norm_num)) (square_nn ..)

theorem frequent_base :
    ∃ᶠ n : ℕ in atTop, Even n ∧ ∀ D ∈ Icc (powerAt n (1/5)) (8*standard n),
      ∀ H ∈ Icc (powerAt n (1/5)) (8*standard n),
      capacityAt n / 256000000000 ≤ duoBase n D H := by
  refine (ProductBox.frequent_rich.and_eventually old_surplus).mono ?_
  rintro n ⟨⟨ev,y,hy,_,h⟩,ht⟩
  exact ⟨ev,fun D hd H hH => by linarith only [h,ht y hy D hd H hH]⟩

#print axioms square_gains
#print axioms old_reversed
#print axioms old_surplus
#print axioms frequent_base

end ZwsAudit.PrimeMark
end
