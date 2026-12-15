import ZwsCheckCapDiagonal

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

structure Admits (n a b r Z : ℕ) (W : Finset ℕ) (K : ℝ) : Prop where
  hw : Window n a b
  even : Even n
  rows : GoodRows n a b K
  price : Price n
  cost : 0 ≤ K
  pr : 1 ≤ r
  size : 1 ≤ Z
  hp : primes W
  pre : survives W r
  room : r * (modulus W * (Z*Z)) ≤ a

def allowed (n r Z : ℕ) (W : Finset ℕ) := basis (n*r*modulus W) Z

def main (n a b r : ℕ) (W : Finset ℕ) :=
  densityRow n a b r * Sieve.density (localMass n) W

def expense (n : ℕ) (W : Finset ℕ) (K : ℝ) := (2:ℝ)^W.card * Real.log n^2 * K

def weightAt (S : Finset ℕ) := ∏ p ∈ S, ((p:ℝ)-1)⁻¹

def sumAt (n a b r : ℕ) (W S T : Finset ℕ) :=
  raw n a b r (fun X => Sieve.density X W * probe n S X * probe n T X)

theorem allowed_legal (hS : S ∈ allowed n r Z W) :
    primes S ∧ survives S n ∧ survives S r ∧ Disjoint W S ∧ modulus S ≤ Z := by
  obtain ⟨ha,hb,hc⟩ := basis_iff.mp hS
  refine ⟨ha,?_,?_,?_,hc⟩
  · exact fun p hp h => hb p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h r) _)
  · exact fun p hp h => hb p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h n) _)
  exact disjoint_left.mpr fun p hw hp => hb p hp (dvd_mul_of_dvd_right
    (dvd_prod_of_mem (fun i => i) hw) _)

theorem row_nn (hw : Window n a b) (r : ℕ) : 0 ≤ densityRow n a b r :=
  mul_nonneg (expected_range hw).1 (mass_nonneg _ _)

theorem main_nn (h : Admits n a b r Z W K) : 0 ≤ main n a b r W :=
  mul_nonneg (row_nn h.hw _) (density_nonneg h.even h.hp)

theorem cell_upper (h : Admits n a b r Z W K) (hS : S ∈ allowed n r Z W)
    (hT : T ∈ allowed n r Z W) :
    sumAt n a b r W S T ≤ (if S = T then main n a b r W * weightAt S else 0) +
      expense n W K := by
  obtain ⟨hp,_,hs,hd,hu⟩ := allowed_legal hS
  obtain ⟨hq,_,ht,he,hv⟩ := allowed_legal hT
  let P := W ∪ (S ∪ T)
  have hP : primes P := h.hp.join (hp.join hq)
  have hR : survives P r := by
    intro p hx
    exact (mem_union.mp hx).elim (h.pre p) (fun i => (mem_union.mp i).elim (hs p) (ht p))
  have hm : r * modulus P ≤ a := by
    refine le_trans (Nat.mul_le_mul_left _
      ((modulus_join (hp.join hq) W).trans (Nat.mul_le_mul_left _
        ((modulus_join hq S).trans (Nat.mul_le_mul hu hv))))) h.room
  have hn : modulus P ≤ n := (Nat.le_mul_of_pos_left _ h.pr).trans (hm.trans (h.hw.sorted.trans h.hw.ab.2.2))
  let A := atomA n W S T
  let B := atomB n W S T
  have hc := raw_error h.hw h.rows h.pr hP hR hm A B
  have h1 := size_bound h.even h.price hP hn (show W ⊆ P from subset_union_left) S T
  have h2 := (abs_le.mp (hc.trans (mul_le_mul_of_nonneg_right h1 h.cost))).2
  have h3 := mul_le_mul_of_nonneg_left (mass_diag h.even h.hp hp hd he) (row_nn h.hw r)
  have h4 : sumAt n a b r W S T = raw n a b r (affine P A B) := by
    unfold sumAt raw
    refine sum_congr rfl fun p _ => ?_
    rw [show affine P A B (flag (n-p)) = _ from product_formula hd he n (n-p)]
  rw [h4]
  refine (sub_le_iff_le_add'.mp h2).trans (add_le_add_left ?_ _)
  simpa only [mul_ite,mul_zero,← mul_assoc,main,weightAt] using h3

#print axioms cell_upper

end ZwsAudit.Cap
end
