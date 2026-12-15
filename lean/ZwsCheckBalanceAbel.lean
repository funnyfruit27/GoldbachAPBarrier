import ZwsCheckSieveResidual

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {G : ℕ → ℝ}

theorem diminishing_core (hab : a ≤ b)
    (hmon : ∀ i j, a ≤ i → i ≤ j → j ≤ b → G j ≤ G i)
    (h : ∀ j, a ≤ j → j ≤ b → |∑ p ∈ Ioc a j, F p| ≤ K) :
    |(∑ p ∈ Ioc a b, G p * F p) - G b * ∑ p ∈ Ioc a b, F p| ≤ (G a - G b) * K := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hle : b ≤ b+1 := Nat.le_succ b
    have hi := ih (fun i j hi hj hk => hmon i j hi hj (hk.trans hle))
      (fun j h1 h2 => h j h1 (h2.trans hle))
    have hf : Ioc a (b+1) = insert (b+1) (Ioc a b) := by
      ext x
      rw [mem_insert,mem_Ioc,mem_Ioc]
      omega
    have hx : b+1 ∉ Ioc a b := by simp
    rw [hf,sum_insert hx,sum_insert hx]
    let B := ∑ p ∈ Ioc a b, F p
    let C := ∑ p ∈ Ioc a b, G p * F p
    have ht := hmon b (b+1) hb hle le_rfl
    calc
      _ = |(C - G b * B) + (G b-G (b+1)) * B| := by dsimp [C,B]; congr 1; ring
      _ ≤ |C - G b * B| + |(G b-G (b+1)) * B| := abs_add_le _ _
      _ ≤ (G a-G b)*K + (G b-G (b+1))*K := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]
        exact add_le_add hi (mul_le_mul_of_nonneg_left (h b hb hle) (sub_nonneg.mpr ht))
      _ = _ := by ring

theorem diminishing (hab : a ≤ b)
    (hmon : ∀ i j, a ≤ i → i ≤ j → j ≤ b → G j ≤ G i) (hg : 0 ≤ G b)
    (h : ∀ j, a ≤ j → j ≤ b → |∑ p ∈ Ioc a j, F p| ≤ K) :
    |∑ p ∈ Ioc a b, G p * F p| ≤ G a * K := by
  have hi := diminishing_core hab hmon h
  have ht := mul_le_mul_of_nonneg_left (h b hab le_rfl) hg
  have he := abs_sub_le (∑ p ∈ Ioc a b, G p * F p) (G b * ∑ p ∈ Ioc a b, F p) 0
  rw [sub_zero, sub_zero,abs_mul,abs_of_nonneg hg] at he
  exact he.trans ((add_le_add hi ht).trans (le_of_eq (by ring)))

#print axioms diminishing_core
#print axioms diminishing

end ZwsAudit.Balance
end
