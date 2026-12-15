import ZwsCheckRougherAdverse

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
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

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem card_negative (h : Ready n Q C T) (ev : Even n) (hw : Piece n a b)
    (hh : n * sigma n / 8 ≤ -roughCorrelation n a b Q M) :
    n * sigma n ^ 2 ≤ 278784 * envelope n ^ 12 * (adverse n a b Q M).card := by
  have hs := sigma_ge (by have := h.big; omega : 2 ≤ n) ev
  have hn := h.pos
  have hv : (0:ℝ) < n := by positivity
  have hz : 0 ≤ sigma n := zero_le_one.trans hs
  have hu : adverse n a b Q M ⊆ Ioo 0 n :=
    fun p hp => contained h hw (mem_filter.mp (mem_filter.mp hp).1).1
  have hp := pow_le_pow_left₀ (by positivity) (hh.trans (adverse_sum n a b Q M)) 2
  rw [neg_sq] at hp
  have hc := sum_mul_sq_le_sq_mul_sq (adverse n a b Q M) (fun _ => (1:ℝ)) (baseValue n Q)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  have he := (hp.trans hc).trans (mul_le_mul_of_nonneg_left (base_mean h hu) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ hv
  linarith only [he]

theorem numerous (g : Global) (hj : 1 ≤ j) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      ∀ z, useful n j z → ∀ U, tiny z U →
      n * sigma n ^ 2 ≤ 278784 * envelope n ^ 12 *
        (adverse n (start n) (stop n) (standard n) (modulus U)).card := by
  filter_upwards [budget_forced g hj,set_up g zero_lt_one,eventually_ge_atTop 4096]
    with n h hh hn ev hm z hz U hu
  obtain ⟨_,_,hr,_⟩ := hh ev _ (standard_scale hn).ok
  exact card_negative hr ev (full n) (h ev hm z hz U hu)

lemma no_small_factor (hp : ∀ d ∈ Icc 2 X, ¬ d ∣ p) : factor X p = levelSum X := by
  unfold factor block levelSum
  refine sum_congr rfl fun q hq => ?_
  have h1 : 1 ∈ q.divisors := Nat.mem_divisors.mpr
    ⟨one_dvd _,(Nat.pos_of_ne_zero (by have := mem_Icc.mp hq;omega)).ne'⟩
  rw [sum_eq_single_of_mem 1 h1]
  · simp [weight]
  intro d hd hne
  have hh := mem_Icc.mp (Zero.div_range hq hd)
  have h := hp d (mem_Icc.mpr ⟨by omega, hh.2⟩)
  simp [h]

lemma prime_divisor (hq : 1 ≤ Q) (hp : profile Q p < 0) :
    ∃ r, Nat.Prime r ∧ r ≤ 8*Q ∧ r ∣ p := by
  by_contra! hh
  have h0 (X : ℕ) (hx : X ≤ 8*Q) : factor X p = levelSum X := by
    refine no_small_factor (fun d hd he => ?_)
    have hv := mem_Icc.mp hd
    have hl := Nat.minFac_prime (by omega : d ≠ 1)
    exact hh _ hl ((Nat.minFac_le (by omega : 0 < d)).trans (hv.2.trans hx))
      (dvd_trans (Nat.minFac_dvd d) he)
  have hg : 0 < gap Q := lt_of_lt_of_le (by norm_num) (gap_lower hq)
  have hl : profile Q p = log p := by
    rw [profile,h0 Q (by omega),h0 (8*Q) le_rfl,blend]
    change levelSum Q + gap Q * ((log p - levelSum Q) / gap Q) = log p
    field_simp
    ring
  exact (log_nn p).not_gt (hl ▸ hp)

#print axioms card_negative
#print axioms numerous
#print axioms prime_divisor

end ZwsAudit.Rougher
end
