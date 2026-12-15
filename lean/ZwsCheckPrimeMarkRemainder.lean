import ZwsCheckPrimeMarkImage

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma above_pair (hr : beyond z R) (hq : q ∈ words z X) (hd : d ∈ q.divisors) :
    beyond z (R*d) := by
  intro p hp h
  exact (hp.dvd_mul.mp h).elim (hr p hp) fun ht =>
    (mem_filter.mp hq).2.2 p hp (dvd_trans ht (Nat.dvd_of_mem_divisors hd))

lemma by_pair (hR : 0 < R) (hr : beyond z R) (hu : u ∈ tests z) (hv : v ∈ tests z)
    (hq : q ∈ words z X) (hs : s ∈ words z X) (h c : ℕ) :
    |∑ d ∈ q.divisors, ∑ e ∈ s.divisors,
      Tune.weight q d * Tune.weight s e *
      (lineSieve h ((R*d).lcm (R*e)) c z).rem (u.lcm v)| ≤
        ((X:ℝ)^2)^2 * (5*(z:ℝ)^2) := by
  let A := ∑ d ∈ q.divisors, |Tune.weight q d|
  let B := ∑ e ∈ s.divisors, |Tune.weight s e|
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  have hx : A * B ≤ ((X:ℝ)^2)^2 :=
    (mul_le_mul (net_size hq) (net_size hs) hB (sq_nonneg _)).trans_eq (sq _).symm
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 5*(z:ℝ)^2))
  unfold A B
  rw [sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  rw [mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (single_charge
    (Nat.lcm_pos (Nat.mul_pos hR (Nat.pos_of_mem_divisors hd))
      (Nat.mul_pos hR (Nat.pos_of_mem_divisors he)))
    (Pivot.both_lcm (above_pair hr hq hd) (above_pair hr hs he)) hu hv h c)
    (by positivity)

theorem net_error (hR : 0 < R) (hr : beyond z R) (hu : u ∈ tests z) (hv : v ∈ tests z)
    (X h : ℕ) (c : Bool) :
    |(Pivot.quadraticSieve (sieveNet z X R) (R*X) h z c).rem (u.lcm v)| ≤
      5*(z:ℝ)^2*(X:ℝ)^6 := by
  rw [Pivot.remainders,net_double hR z X
    (fun d e => (lineSieve h (d.lcm e) (Pivot.centerAt c h) z).rem (u.lcm v))]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hx := pow_le_pow_left₀ (Nat.cast_nonneg _) (words_size z X) 2
  have hu1 := mul_le_mul_of_nonneg_right hx
    (by positivity : 0 ≤ ((X:ℝ)^2)^2 * (5*(z:ℝ)^2))
  calc
    _ ≤ ∑ _q ∈ words z X, ∑ _s ∈ words z X, ((X:ℝ)^2)^2 * (5*(z:ℝ)^2) :=
      sum_le_sum fun _ hq => (abs_sum_le_sum_abs ..).trans
        (sum_le_sum fun _ hs => by_pair hR hr hu hv hq hs _ _)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      linarith only [hu1]

#print axioms above_pair
#print axioms by_pair
#print axioms net_error

end ZwsAudit.PrimeMark
end
