import ZwsCheckPrimeMarkSize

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

def sieveNet (z X R t : ℕ) := ∑ q ∈ words z X, ∑ d ∈ q.divisors,
  if t = R*d then Tune.weight q d else 0

lemma extent (hq : q ∈ words z X) (hd : d ∈ q.divisors) (hr : 0 < R) :
    R*d ∈ Icc 1 (R*X) :=
  mem_Icc.mpr ⟨Nat.mul_pos hr (Nat.pos_of_mem_divisors hd),
    Nat.mul_le_mul_left R ((Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hq).1).1 (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp (mem_filter.mp hq).1).2)⟩

theorem net_eval (hr : 0 < R) (z X : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Icc 1 (R*X), sieveNet z X R t * f t =
    ∑ q ∈ words z X, ∑ d ∈ q.divisors, Tune.weight q d * f (R*d) := by
  simp only [sieveNet,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  simp only [ite_mul,zero_mul,sum_ite_eq',ite_eq_left (extent hq hd hr)]

lemma net_double (hr : 0 < R) (z X : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ t ∈ Icc 1 (R*X), ∑ u ∈ Icc 1 (R*X), sieveNet z X R t * sieveNet z X R u * f t u =
    ∑ q ∈ words z X, ∑ s ∈ words z X, ∑ d ∈ q.divisors, ∑ e ∈ s.divisors,
      Tune.weight q d * Tune.weight s e * f (R*d) (R*e) := by
  simp only [mul_assoc,← mul_sum]
  rw [net_eval hr]
  refine sum_congr rfl fun q _ => ?_
  simp only [net_eval hr,mul_sum]
  rw [sum_comm]

lemma sigma_at_zero (hq : 1 ≤ q) : singularTermBinary q 0 = Zero.coeff q := by
  rw [← binaryTerm_eq,binaryTerm,sum_eq_single_of_mem 1
    (Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩),pclean1,mul_one]
  intro d _ hn
  simp [primeClean,Zero.clean,hn]

lemma pair_eval (_hr : 0 < R) (hq : 1 ≤ q) (hs : 1 ≤ s) :
    (∑ d ∈ q.divisors, ∑ e ∈ s.divisors,
       Tune.weight q d * Tune.weight s e * ((Nat.lcm (R*d) (R*e):ℝ)⁻¹)) =
      (if q = s then Zero.coeff s else 0) / R := by
  rw [← sigma_at_zero hs,← Tune.diagonal 0 hq hs,sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [Coupled.rate,ite_eq_left (dvd_zero _),Nat.lcm_mul_left,Nat.cast_mul]
  simp only [mul_inv,div_eq_mul_inv]
  ring

theorem exact_form (hr : 0 < R) (z X : ℕ) :
    Pivot.gcdForm (sieveNet z X R) (R*X) = massAt z X / R := by
  simp only [Pivot.gcdForm,div_eq_mul_inv]
  rw [net_double hr,massAt,sum_mul]
  refine sum_congr rfl fun q hq => ?_
  have he := (mem_Icc.mp (mem_filter.mp hq).1).1
  rw [sum_eq_single_of_mem q hq]
  · rw [pair_eval hr he he,ite_eq_left rfl,div_eq_mul_inv]
  intro s hs hh
  rw [pair_eval hr he (mem_Icc.mp (mem_filter.mp hs).1).1,ite_eq_right (Ne.symm hh),zero_div]

#print axioms extent
#print axioms net_eval
#print axioms net_double
#print axioms sigma_at_zero
#print axioms pair_eval
#print axioms exact_form

end ZwsAudit.PrimeMark
end
