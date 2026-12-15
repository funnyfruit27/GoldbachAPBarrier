import ZwsCheckTuneCoeff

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

def block (Q : ℕ) (f : ℕ → ℝ) :=
  ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, weight q d * f d

def truncSigma (n Q : ℕ) := ∑ q ∈ Icc 1 Q, singularTermBinary q n

def levelSum (Q : ℕ) := ∑ q ∈ Icc 1 Q, Zero.coeff q

def factor (Q p : ℕ) := block Q (fun d => if d ∣ p then 1 else 0)

lemma prefix_eq (n Q : ℕ) : truncSigma n Q = Zero.combine Q (primeClean n) := by
  exact sum_congr rfl fun q _ => (binaryTerm_eq n q).symm

theorem block_mixed (n Q : ℕ) : block Q (localMass n) = truncSigma n Q :=
  sum_congr rfl fun _ _ => mixed n _

theorem block_crt (n X Y : ℕ) :
    block X (fun e => block Y (fun d => rate n e d)) = truncSigma n (min X Y) := by
  calc
    _ = ∑ r ∈ Icc 1 X, ∑ q ∈ Icc 1 Y,
        (if r = q then singularTermBinary q n else 0) := by
      simp only [block,mul_sum,← mul_assoc]
      refine sum_congr rfl fun r hr => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q hq => diagonal n (mem_Icc.mp hr).1 (mem_Icc.mp hq).1
    _ = _ := by
      rw [sum_comm]
      simp only [sum_ite_eq',← sum_filter]
      have hh : (Icc 1 Y).filter (fun q => q ∈ Icc 1 X) = Icc 1 (min X Y) := by
        ext q
        simp only [mem_filter,mem_Icc,le_min_iff]
        tauto
      rw [hh,truncSigma]

lemma at_prime (hp : Nat.Prime p) (hu : Q < p) : factor Q p = levelSum Q := by
  unfold factor block levelSum
  refine sum_congr rfl fun q hq => ?_
  have h1 : 1 ∈ q.divisors := Nat.mem_divisors.mpr
    ⟨one_dvd _,(Nat.pos_of_ne_zero (by have := mem_Icc.mp hq;omega)).ne'⟩
  rw [sum_eq_single_of_mem 1 h1]
  · simp [weight]
  intro d hd hne
  have hd' : d < p := (Nat.le_of_dvd (mem_Icc.mp hq).1 (Nat.dvd_of_mem_divisors hd)).trans_lt
    ((mem_Icc.mp hq).2.trans_lt hu)
  have h : ¬d ∣ p := fun hx => hd'.ne ((Nat.dvd_prime hp).mp hx |>.resolve_left hne)
  simp [h]

#print axioms prefix_eq
#print axioms block_mixed
#print axioms block_crt
#print axioms at_prime

end ZwsAudit.Tune
end
