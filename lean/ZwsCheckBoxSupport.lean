import ZwsCheckBoxLaw

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

def field (n : ℕ) := (Icc 1 n).filter Nat.Prime

theorem field_ok (n : ℕ) : primes (field n) :=
  fun _ hp => (mem_filter.mp hp).2

structure Room (n Z : ℕ) (W : Finset ℕ) : Prop where
  ev : Even n
  price : Price n
  large : 1 ≤ Real.log n
  warm : primes W
  safe : survives W n
  budget : modulus W * (Z*Z) ≤ n

def envelope (n : ℕ) (W S T : Finset ℕ) :=
  affine (W ∪ (S ∪ T)) (atomA n W S T) (atomB n W S T)

def principal (n Z : ℕ) (W : Finset ℕ) (m : ℕ) :=
  ∑ S ∈ allowed n 1 Z W, ∑ T ∈ allowed n 1 Z W, envelope n W S T (localMass m)

theorem legal (h : Room n Z W) (hs : S ∈ allowed n 1 Z W) (ht : T ∈ allowed n 1 Z W) :
    primes (W ∪ (S ∪ T)) ∧ survives (W ∪ (S ∪ T)) n ∧
    modulus (W ∪ (S ∪ T)) ≤ n ∧ W ∪ (S ∪ T) ⊆ field n := by
  obtain ⟨hp,hx,_,_,hu⟩ := allowed_legal hs
  obtain ⟨hq,hy,_,_,hv⟩ := allowed_legal ht
  have pp := h.warm.join (hp.join hq)
  have hm := ((modulus_join (hp.join hq) W).trans (Nat.mul_le_mul_left _
        ((modulus_join hq S).trans (Nat.mul_le_mul hu hv)))).trans h.budget
  refine ⟨pp,fun p i => (mem_union.mp i).elim (h.safe p)
    (fun j => (mem_union.mp j).elim (hx p) (hy p)),hm,?_⟩
  intro p i
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pp p i).pos,(Nat.le_of_dvd (mod_pos pp)
    (dvd_prod_of_mem (fun i => i) i)).trans hm⟩,pp p i⟩

theorem binary_major (n Z : ℕ) (W : Finset ℕ) (m : ℕ) :
    major n 1 Z W (flag m) = ∑ S ∈ allowed n 1 Z W,
      ∑ T ∈ allowed n 1 Z W, envelope n W S T (flag m) := by
  rw [Cap.major,pow_two,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun S hs => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T ht => ?_
  rw [envelope,product_formula (allowed_legal hs).2.2.2.1 (allowed_legal ht).2.2.2.1,mul_assoc]

theorem average (h : Room n Z W) (m : ℕ) :
    (∑ U ∈ (field n).powerset, law (localMass m) (field n) U *
      major n 1 Z W (flag (modulus U))) = principal n Z W m := by
  simp only [binary_major,mul_sum]
  rw [sum_comm,principal]
  refine sum_congr rfl fun S hs => ?_
  rw [sum_comm]
  exact sum_congr rfl fun T ht => expectation (field_ok _) (legal h hs ht).2.2.2 _ _ _

#print axioms average

end ZwsAudit.Box
end
