import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Factors
import Mathlib.Data.List.Basic

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/-- m is the rough summand on the left of the midpoint. -/
def pool (n : ℕ) :=
  (Icc (n-5*n/8) ((n-1)/2)).filter (fun m => (n-m).Prime ∧ 1 < m ∧ n < m.minFac^6)

def thin (n : ℕ) := (pool n).filter fun m => ¬Squarefree m
def thick (n : ℕ) := (pool n).filter fun m => Squarefree m ∧ 4 ≤ m.primeFactorsList.length
def saved (n : ℕ) := (pool n).filter fun m => Squarefree m ∧ m.primeFactorsList.length ≤ 3
def jointSet (n : ℕ) := (saved n).filter fun m => ¬Nat.Prime m

lemma pool_info (h : m ∈ pool n) :
    1 < m ∧ 2*m < n ∧ 3*n ≤ 8*m ∧ 8*m ≤ 5*n ∧ (n-m).Prime ∧ n < m.minFac^6 := by
  obtain ⟨hi,hp,h1,hf⟩ := mem_filter.mp h
  rw [mem_Icc] at hi
  exact ⟨h1,by omega,by omega,by omega,hp,hf⟩

lemma factor_floor (h : m ∈ pool n) (hp : p ∈ m.primeFactorsList) :
    n < p^6 ∧ (n:ℝ)^(1/6:ℝ) < p := by
  obtain ⟨h1,_,_,_,_,hf⟩ := pool_info h
  obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList (by omega : m ≠ 0)).mp hp
  have he := hf.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) 6)
  refine ⟨he,?_⟩
  by_contra! hu
  have hz := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 6
  rw [← Real.rpow_mul_natCast (by positivity),show (1/6:ℝ)*(6:ℕ)=1 by norm_num,
    Real.rpow_one] at hz
  exact he.not_ge (by exact_mod_cast hz)

lemma at_most_five (h : m ∈ pool n) : m.primeFactorsList.length ≤ 5 := by
  obtain ⟨h1,h2,_,_,_,hf⟩ := pool_info h
  have he := List.pow_length_le_prod m.primeFactorsList m.minFac (fun p hp => by
    obtain ⟨hpr,hd⟩ := (Nat.mem_primeFactorsList (by omega : m ≠ 0)).mp hp
    exact Nat.minFac_le_of_dvd hpr.two_le hd)
  rw [Nat.prod_primeFactorsList (by omega : m ≠ 0)] at he
  by_contra! hu
  have hh := Nat.pow_le_pow_right (Nat.minFac_pos m) (by omega : 6 ≤ m.primeFactorsList.length)
  omega


#print axioms pool_info
#print axioms factor_floor
#print axioms at_most_five

end ZwsAudit.Gate
end
