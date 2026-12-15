import ZwsCheckMarkedSegment

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def beyond (z p : ℕ) := ∀ r : ℕ, r.Prime → r ∣ p → z < r

lemma beyond_wheel (h : p.gcd (wheel n j) = 1) : beyond (rangeLimit n j) p := by
  intro r hr hd
  by_contra! hn
  have hm : r ∈ Cap.primesTo (rangeLimit n j) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le,hn⟩,hr⟩
  have hh : r ∣ wheel n j := dvd_prod_of_mem (fun r => r) hm
  have h1 := Nat.dvd_gcd hd hh
  rw [h] at h1
  exact hr.ne_one (Nat.eq_one_of_dvd_one h1)

lemma small_value (hz : ∀ r : ℕ, r.Prime → z < r → 2 ≤ (r:ℝ)^β)
    (hp : 1 ≤ p) (h : beyond z p) :
    tau p ≤ (p:ℝ)^β := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases h1 : p = 1
    · simp [tau,h1]
    have hu := Nat.minFac_prime h1
    have hd := Nat.minFac_dvd p
    have hr := h p.minFac hu hd
    have h2 := Nat.div_lt_self hp hu.one_lt
    have h3 := Nat.div_pos (Nat.le_of_dvd hp hd) hu.pos
    have hf := ih _ h2 h3 (fun r hs hh => h r hs (dvd_trans hh (Nat.div_dvd_of_dvd hd)))
    have hx : tau p.minFac ≤ (p.minFac:ℝ)^β := by
      have hf : tau p.minFac = 2 := by simp [tau,hu.divisors,Ne.symm hu.ne_one]
      rw [hf]
      exact hz _ hu hr
    have ht := (tau_mul (p/p.minFac) p.minFac).trans (mul_le_mul hf hx (tau_nn _) (by positivity))
    rw [← Real.mul_rpow (by positivity) (by positivity),← Nat.cast_mul,Nat.div_mul_cancel hd] at ht
    exact ht

lemma standard_floor (n : ℕ) : standard n = ⌊fourth n⌋₊ := by simp [standard,optimum]

lemma standard_log (hn : 4096 ≤ n) : log n ≤ 8 * log (standard n) := by
  have ht := fourth_ge hn
  have h1 : 2 ≤ (standard n:ℝ) := by
    rw [standard_floor]
    linarith only [ht,Nat.lt_floor_add_one (fourth n)]
  have h2 : fourth n ≤ (standard n:ℝ)^2 := by
    rw [standard_floor] at *
    nlinarith only [h1,Nat.lt_floor_add_one (fourth n)]
  have hv : (n:ℝ) ≤ ((standard n:ℝ)^2)^4 :=
    (fourth_four n).symm.le.trans (pow_le_pow_left₀ (by unfold fourth;positivity) h2 4)
  have hh := Real.log_le_log (by positivity) hv
  rw [log_pow,log_pow] at hh
  norm_num at hh
  linarith

#print axioms beyond_wheel
#print axioms small_value
#print axioms standard_log

end ZwsAudit.Marked
end
