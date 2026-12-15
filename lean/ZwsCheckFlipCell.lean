import ZwsCheckFlipAffine

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

structure Can (n a b u r Z : ℕ) (W : Finset ℕ) (K : ℝ) : Prop where
  hw : Window n a b
  even : Even n
  rows : GoodTheta K
  price : Price n
  cost : 0 ≤ K
  pr : 1 ≤ r
  cop : r.Coprime n
  size : 1 ≤ Z
  hp : primes W
  pre : survives W r
  pre' : survives W n
  above : 2 ≤ u
  below : u ≤ n
  log : 1 ≤ Real.log (n/r:ℕ)
  room : modulus W * (Z*Z) ≤ u

def expectedAt (n a b u r : ℕ) (W : Finset ℕ) :=
  width n a b u r * Sieve.density (localMass n) W

def cross (n a b u r : ℕ) (W S T : Finset ℕ) :=
  weighted n a b u r (fun X => Sieve.density X W * probe n S X * probe n T X)

theorem cell_cap (h : Can n a b u r Z W K) (hS : S ∈ allowed n r Z W)
    (hT : T ∈ allowed n r Z W) :
    cross n a b u r W S T ≤ (if S = T then expectedAt n a b u r W * weightAt S else 0) +
      expense n W (lineE n r K) := by
  obtain ⟨hp,hS',hs,hd,hu⟩ := allowed_legal hS
  obtain ⟨hq,hT',ht,he,hv⟩ := allowed_legal hT
  let P := W ∪ (S ∪ T)
  have hP : primes P := h.hp.join (hp.join hq)
  have hR : survives P r := by
    intro p hx
    exact (mem_union.mp hx).elim (h.pre p) (fun i => (mem_union.mp i).elim (hs p) (ht p))
  have hN : survives P n := by
    intro p hx
    exact (mem_union.mp hx).elim (h.pre' p) (fun i => (mem_union.mp i).elim (hS' p) (hT' p))
  have hm : modulus P ≤ u := le_trans ((modulus_join (hp.join hq) W).trans
    (Nat.mul_le_mul_left _ ((modulus_join hq S).trans (Nat.mul_le_mul hu hv)))) h.room
  let A := atomA n W S T
  let B := atomB n W S T
  have hc := weighted_error h.hw h.pr h.cop hP hN hR hm h.rows h.cost h.above h.log A B
  have h1 := size_bound h.even h.price hP (hm.trans h.below) (show W ⊆ P from subset_union_left) S T
  have h2 := (abs_le.mp (hc.trans (mul_le_mul_of_nonneg_right h1 (lineE_nn n r h.cost)))).2
  have h3 := mul_le_mul_of_nonneg_left (mass_diag h.even h.hp hp hd he)
    (show 0 ≤ width n a b u r by unfold width; positivity)
  have h4 : cross n a b u r W S T = weighted n a b u r (affine P A B) := by
    unfold cross weighted
    refine sum_congr rfl fun p _ => ?_
    rw [show affine P A B (flag (n-r*p)) = _ from product_formula hd he n (n-r*p)]
  rw [h4]
  refine (sub_le_iff_le_add'.mp h2).trans (add_le_add_left ?_ _)
  simpa only [mul_ite,mul_zero,← mul_assoc,expectedAt,weightAt] using h3

#print axioms cell_cap

end ZwsAudit.Flip
end
