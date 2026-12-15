import ZwsCheckTuneRam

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

def normal (q : ℕ) := mob q / q.totient
def weight (q d : ℕ) := Zero.coeff q * (mob d * d)

lemma sq_mob (h : Squarefree q) : mob q ^ 2 = 1 := by
  rw [mob,← Int.cast_pow,ArithmeticFunction.moebius_sq_eq_one_of_squarefree h,Int.cast_one]

lemma weight_eq (hd : d ∈ q.divisors) :
    weight q d = normal q * mob (q/d) * d := by
  unfold weight normal Zero.coeff
  by_cases h : Squarefree q
  · have hx := Nat.dvd_of_mem_divisors hd
    have hc : d.Coprime (q/d) := Nat.coprime_of_squarefree_mul (by
      rw [Nat.mul_div_cancel' hx]; exact h)
    have he : mob q = mob d * mob (q/d) := by
      simpa only [Nat.mul_div_cancel' hx] using Zero.mob_mul hc
    have hz := sq_mob (h.squarefree_of_dvd hx)
    have hu : mob q * mob d = mob (q/d) := by
      rw [he,mul_right_comm,← sq,hz,one_mul]
    rw [← hu]
    ring
  have hz : mob q = 0 := by rw [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h];simp
  simp [hz]

lemma diagonal_rate (he : 1 ≤ e) (hd : 1 ≤ d) :
    (e:ℝ) * d * rate n e d = hits n (e.gcd d) := by
  rw [rate,hits]
  split
  · have hx : (e:ℝ) * d = (e.gcd d:ℝ) * (e.lcm d:ℝ) := by
      exact_mod_cast (Nat.gcd_mul_lcm e d).symm
    have hp : (0:ℝ) < e.lcm d := by exact_mod_cast Nat.lcm_pos he hd
    rw [hx,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
  rw [mul_zero]

theorem diagonal (n : ℕ) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    ∑ e ∈ r.divisors, ∑ d ∈ q.divisors, weight r e * weight q d * rate n e d =
      if r = q then singularTermBinary q n else 0 := by
  calc
    _ = normal r * normal q * raw r (fun e => raw q (fun d => hits n (e.gcd d))) := by
      simp only [raw,mul_sum]
      refine sum_congr rfl fun e he => sum_congr rfl fun d hd => ?_
      rw [weight_eq he,weight_eq hd,
        ← diagonal_rate (Nat.pos_of_mem_divisors he) (Nat.pos_of_mem_divisors hd)]
      ring
    _ = _ := by
      rw [orthogonal n hr hq]
      split
      · rename_i he
        rw [he,singularTermBinary,ite_eq_right (by omega : ¬ q = 0),normal,ram,mob]
        ring
      rw [mul_zero]

lemma mixed_rate (n q d : ℕ) :
    weight q d * localMass n d = Zero.coeff q * primeClean n d := by
  by_cases hh : d.Coprime n
  · rw [weight,localMass,primeClean,Zero.clean,ite_eq_left hh,ite_eq_left hh.symm]
    ring
  simp [localMass,primeClean,Zero.clean,hh,show ¬n.Coprime d from fun h => hh h.symm]

theorem mixed (n q : ℕ) :
    ∑ d ∈ q.divisors, weight q d * localMass n d = singularTermBinary q n := by
  simp only [mixed_rate,← mul_sum]
  exact binaryTerm_eq n q

#print axioms weight_eq
#print axioms diagonal
#print axioms mixed

end ZwsAudit.Tune
end
