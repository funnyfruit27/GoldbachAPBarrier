import ZwsCheckSieveSplit

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {P : Finset ℕ} {v : ℝ}

def Upper (n a b : ℕ) : Prop := Window n a b ∧ 8*b ≤ 5*n
def oddSide (n a b : ℕ) (P : Finset ℕ) := signedSet n a b P (-1)
def compounds (n a b : ℕ) (P : Finset ℕ) :=
  (oddSide n a b P).filter fun p => ¬(n-p).Prime
def primeSide (n a b : ℕ) (P : Finset ℕ) :=
  (oddSide n a b P).filter fun p => (n-p).Prime

theorem odd_mem {p : ℕ} (hp : p ∈ oddSide n a b P) :
    (a < p ∧ p ≤ b) ∧ p.Prime ∧ survives P (n-p) ∧ shifted n p = -1 := by
  simpa only [oddSide,signedSet,sifted,samples,mem_filter,mem_Ioc,and_assoc] using hp

theorem primeSide_sub (hw : Upper n a b) (P : Finset ℕ) :
    primeSide n a b P ⊆ hits n := by
  obtain ⟨hwd,he⟩ := hw
  have hn := hwd.large
  have hl := hwd.lower
  intro p hp
  obtain ⟨ht,hp'⟩ := mem_filter.mp hp
  obtain ⟨⟨hu,hv⟩,hpr,-⟩ := odd_mem ht
  have hco : p.Coprime (p+(n-p)) := by
    rw [Nat.coprime_comm,Nat.coprime_self_add_left]
    exact ((Nat.coprime_primes hpr hp').mpr (by omega)).symm
  rw [Nat.add_sub_of_le (by omega : p ≤ n)] at hco
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_center.mpr
    ⟨by omega,by omega,by omega,hco⟩,by omega,by omega⟩,hpr,hp'⟩

theorem split_count (n a b : ℕ) (P : Finset ℕ) :
    ((primeSide n a b P).card:ℝ) + (compounds n a b P).card = (oddSide n a b P).card := by
  unfold primeSide compounds
  exact_mod_cast card_filter_add_card_filter_not (s:=oddSide n a b P) (fun p => (n-p).Prime)

theorem many_factors {u : ℕ} (hu : 1 < u) (hc : ¬u.Prime)
    (hs : (ArithmeticFunction.liouville u : ℝ) = -1) :
    Odd (ArithmeticFunction.cardFactors u) ∧
      3 ≤ ArithmeticFunction.cardFactors u ∧ u.minFac ^ 3 ≤ u := by
  have hn : u ≠ 0 := by omega
  have hodd : Odd (ArithmeticFunction.cardFactors u) := by
    rw [ArithmeticFunction.liouville_apply hn, Int.cast_pow, Int.cast_neg, Int.cast_one] at hs
    refine Nat.not_even_iff_odd.mp fun he => ?_
    rw [he.neg_one_pow] at hs
    norm_num at hs
  have h3 : 3 ≤ ArithmeticFunction.cardFactors u := by
    have hp := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hu
    have hne := mt ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hc
    obtain ⟨k,hk⟩ := hodd
    omega
  refine ⟨hodd,h3,?_⟩
  have hmin := List.pow_length_le_prod u.primeFactorsList u.minFac (fun p hp => by
    obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList hn).mp hp
    exact Nat.minFac_le_of_dvd hpr.two_le hd)
  rw [Nat.prod_primeFactorsList hn] at hmin
  rw [ArithmeticFunction.cardFactors_apply] at h3
  exact (Nat.pow_le_pow_right (Nat.minFac_pos _) h3).trans hmin

theorem compound_arithmetic (hw : Window n a b) (hy : 0 ≤ y)
    (hp : p ∈ compounds n a b (head y)) :
    (a < p ∧ p ≤ b) ∧ p.Prime ∧ Odd (ArithmeticFunction.cardFactors (n-p)) ∧
    3 ≤ ArithmeticFunction.cardFactors (n-p) ∧
    y < ((n-p).minFac : ℝ) ∧ (n-p).minFac ^ 3 ≤ n-p := by
  obtain ⟨ht,hc⟩ := mem_filter.mp hp
  obtain ⟨⟨h1,h2⟩,h3,h4,h5⟩ := odd_mem ht
  have h6 : 1 < n-p := by have := hw.upper; have := hw.large; omega
  obtain ⟨h7,h8,h9⟩ := many_factors h6 hc h5
  refine ⟨⟨h1,h2⟩,h3,h7,h8,lt_of_not_ge fun h => ?_,h9⟩
  exact h4 _ ((mem_head hy).mpr ⟨h,Nat.minFac_prime h6.ne'⟩) (Nat.minFac_dvd _)

#print axioms primeSide_sub
#print axioms split_count
#print axioms many_factors
#print axioms compound_arithmetic

end ZwsAudit.Sieve
end
