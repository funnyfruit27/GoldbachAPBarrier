import ZwsCheckPrimeMarkGridCover

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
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

def gridNodes (Q : ℕ) : Finset ℂ := (Ioc 0 Q).biUnion fun d => primitiveRoots d ℂ

theorem grid_node_card (Q : ℕ) : (gridNodes Q).card = gridRank Q := by
  have hh : (↑(Ioc 0 Q) : Set ℕ).PairwiseDisjoint (fun d => primitiveRoots d ℂ) := by
    intro i hi j hj hij
    rw [Function.onFun,disjoint_left]
    intro z h1 h2
    exact hij (((mem_primitiveRoots (mem_Ioc.mp hi).1).mp h1).unique
      ((mem_primitiveRoots (mem_Ioc.mp hj).1).mp h2))
  rw [gridNodes,card_biUnion hh]
  simp only [Complex.card_primitiveRoots,gridRank]

def gridNode (Q : ℕ) (i : Fin (gridRank Q)) : ℂ :=
  ((equivFinOfCardEq (grid_node_card Q)).symm i).val

lemma grid_inj (Q : ℕ) : Function.Injective (gridNode Q) := by
  intro i j h
  exact (equivFinOfCardEq (grid_node_card Q)).symm.injective (Subtype.ext h)

lemma grid_order (Q : ℕ) (i : Fin (gridRank Q)) :
    0 < orderOf (gridNode Q i) ∧ orderOf (gridNode Q i) ≤ Q := by
  have hh : gridNode Q i ∈ gridNodes Q :=
    ((equivFinOfCardEq (grid_node_card Q)).symm i).property
  obtain ⟨d,hd,hz⟩ := mem_biUnion.mp hh
  have he := (mem_primitiveRoots (mem_Ioc.mp hd).1).mp hz
  rw [← he.unique (IsPrimitiveRoot.orderOf _)]
  exact mem_Ioc.mp hd

lemma grid_nonzero (Q : ℕ) (i : Fin (gridRank Q)) : gridNode Q i ≠ 0 :=
  (IsPrimitiveRoot.orderOf _).ne_zero (grid_order Q i).1.ne'

lemma floor_sqrt_bounds (n : ℕ) :
    powerAt n (1/2) ^ 2 ≤ n ∧ n < (powerAt n (1/2) + 1) ^ 2 := by
  have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (powerAt n (1/2):ℝ) ≤ √(n:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Nat.floor_le (by positivity)
  have h2 : √(n:ℝ) < (powerAt n (1/2):ℝ)+1 := by
    rw [Real.sqrt_eq_rpow]
    exact Nat.lt_floor_add_one _
  exact ⟨by exact_mod_cast (Real.le_sqrt (by positivity) h0).mp h1,
    by exact_mod_cast (Real.sqrt_lt h0 (by positivity)).mp h2⟩

theorem grid_fits (hn : 40000 ≤ n) :
    Coupled.stop n - Coupled.start n ≤ gridRank (powerAt n (1/2)) := by
  let q := powerAt n (1/2)
  have hx : n < (q+1)^2 := (floor_sqrt_bounds n).2
  have hy : 200 ≤ q := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (by omega : q+1 ≤ 200) 2
    omega
  have hh := grid_rank_lower q
  have hz : 36*(q+1)^2+144+72*q ≤ 37*q^2 := by nlinarith
  unfold Coupled.stop Coupled.start
  change _ ≤ gridRank q
  omega

#print axioms grid_node_card
#print axioms grid_inj
#print axioms grid_order
#print axioms grid_nonzero
#print axioms floor_sqrt_bounds
#print axioms grid_fits

end ZwsAudit.PrimeMark
end
