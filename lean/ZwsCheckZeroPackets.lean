import ZwsCheckZeroArithmetic

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def clean (n d : ℕ) : ℝ := if d.Coprime n then mob d else 0
def primeClean (n d : ℕ) : ℝ := clean n d * ((d:ℝ)/d.totient)
def localTerm (n q : ℕ) := coeff q * ∑ d ∈ q.divisors, clean n d
def binaryTerm (n q : ℕ) := coeff q * ∑ d ∈ q.divisors, primeClean n d

@[simp] theorem clean0 (n : ℕ) : clean n 0 = 0 := by simp [clean]
@[simp] theorem clean1 (n : ℕ) : clean n 1 = 1 := by simp [clean]
@[simp] theorem pclean0 (n : ℕ) : primeClean n 0 = 0 := by simp [primeClean]
@[simp] theorem pclean1 (n : ℕ) : primeClean n 1 = 1 := by simp [primeClean]
theorem clean_mul (n : ℕ) (h : a.Coprime b) : clean n (a*b) = clean n a * clean n b := by
  simp only [clean,Nat.coprime_mul_iff_left,mob_mul h]
  split_ifs <;> simp_all
theorem pclean_mul (n : ℕ) (h : a.Coprime b) :
    primeClean n (a*b) = primeClean n a * primeClean n b := by
  rw [primeClean,primeClean,primeClean,clean_mul n h,Nat.totient_mul h,Nat.cast_mul,Nat.cast_mul,
    ← div_mul_div_comm]
  ring
theorem local_mul (n : ℕ) (h : a.Coprime b) :
    localTerm n (a*b) = localTerm n a * localTerm n b := by
  rw [localTerm,localTerm,localTerm,coeff_mul h,
      over_divisors (clean0 n) (clean1 n) (fun h' => clean_mul n h') h]
  ring
theorem binary_mul (n : ℕ) (h : a.Coprime b) :
    binaryTerm n (a*b) = binaryTerm n a * binaryTerm n b := by
  rw [binaryTerm,binaryTerm,binaryTerm,coeff_mul h,
      over_divisors (pclean0 n) (pclean1 n) (fun h' => pclean_mul n h') h]
  ring

theorem local_prime (n : ℕ) (hp : p.Prime) :
    localTerm n p = if p ∣ n then coeff p else 0 := by
  rw [localTerm,hp.divisors,sum_pair hp.one_lt.ne,clean1]
  by_cases hd : p ∣ n <;> simp [clean,hp.coprime_iff_not_dvd,hd,mobp hp]

theorem binary_prime (n : ℕ) (hp : p.Prime) :
    binaryTerm n p = singularTermBinary p n := by
  rw [binaryTerm,hp.divisors,sum_pair hp.one_lt.ne,pclean1,coeffp hp,singularTermBinary_prime hp n]
  by_cases hd : p ∣ n
  · simp [primeClean,clean,hp.coprime_iff_not_dvd,hd]
  have hx : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  simp only [primeClean,clean,hp.coprime_iff_not_dvd,hd,not_false_eq_true,ite_true,ite_false,
    mobp hp,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  field_simp
  ring

theorem localTerm_eq (n q : ℕ) : localTerm n q = if q ∣ n then coeff q else 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => simp [localTerm]
  | one => simp [localTerm]
  | prime_pow p k hp hk =>
    by_cases h : k = 1
    · rw [h,pow_one]; exact local_prime n hp
    simp [localTerm,coeffpow hp (by omega : 2 ≤ k)]
  | coprime a b _ _ h ha hb =>
    have hdiv : a*b ∣ n ↔ a ∣ n ∧ b ∣ n :=
      ⟨fun z => ⟨dvd_trans (dvd_mul_right _ _) z,dvd_trans (dvd_mul_left _ _) z⟩,
      fun z => h.mul_dvd_of_dvd_of_dvd z.1 z.2⟩
    simp only [local_mul n h,ha,hb,hdiv,coeff_mul h]
    split_ifs <;> simp_all

theorem binaryTerm_eq (n q : ℕ) : binaryTerm n q = singularTermBinary q n := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => simp [binaryTerm,singularTermBinary_zero]
  | one => simp [binaryTerm,singularTermBinary_one]
  | prime_pow p k hp hk =>
    by_cases h : k = 1
    · rw [h,pow_one]; exact binary_prime n hp
    have hj : 2 ≤ k := by omega
    rw [binaryTerm,coeffpow hp hj,zero_mul,singularTermBinary_prime_pow_eq_zero hp hj]
  | coprime a b _ _ h ha hb =>
    rw [binary_mul n h,ha,hb,singularTermBinary_mul_coprime h]

#print axioms localTerm_eq
#print axioms binaryTerm_eq

end ZwsAudit.Zero
end
