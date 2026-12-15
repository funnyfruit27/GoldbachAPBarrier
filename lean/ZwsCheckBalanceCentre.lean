import ZwsCheckBalanceLaw

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def rightHalf (n : ℕ) := Ioc (n/2) (5*n/8)
def pairValue (n p : ℕ) := theta p * theta (n-p)

theorem whole_window :
    ∀ᶠ n : ℕ in atTop, Even n → Upper n (n/2) (5*n/8) := by
  filter_upwards [logNatTop.eventually (eventually_ge_atTop 8),eventually_ge_atTop 16]
    with n hl hn
  rintro ⟨t,ht⟩
  exact ⟨⟨hn,hl,by omega,by omega,by omega⟩,by omega⟩

theorem central_mem (hn : 1 ≤ n) :
    p ∈ central n ↔ 3*n ≤ 8*p ∧ 8*p ≤ 5*n := by
  rw [central,mem_filter,mem_Ico,Set.mem_Icc]
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hx,div_le_iff₀ hx]
  constructor
  · intro h
    have h1 : 3*(n:ℝ) ≤ 8*p := by linarith only [h.2.1]
    have h2 : 8*(p:ℝ) ≤ 5*n := by linarith only [h.2.2]
    exact_mod_cast And.intro h1 h2
  intro h
  have h1 : 3*(n:ℝ) ≤ 8*p := by exact_mod_cast h.1
  have h2 : 8*(p:ℝ) ≤ 5*n := by exact_mod_cast h.2
  exact ⟨⟨by omega,by omega⟩,by linarith,by linarith⟩

theorem half_character (n a b : ℕ) :
    exactPairs n a b = ∑ p ∈ Ioc a b, pairValue n p := by
  rw [exactPairs,response,samples,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold pairValue logWeight
  by_cases hp : p.Prime <;> simp [hp,theta]

theorem reflected_all (hn : 1 ≤ n) (he : Even n) :
    n * centralMass n = 2 * exactPairs n (n/2) (5*n/8) + theta (n/2)^2 := by
  obtain ⟨t,ht⟩ := he
  have hc : n/2 ∈ central n := (central_mem hn).mpr ⟨by omega,by omega⟩
  let S := (central n).erase (n/2)
  let A := S.filter (fun p => n/2 < p)
  let B := S.filter (fun p => ¬ n/2 < p)
  have ha : A = rightHalf n := by
    ext p
    simp only [A,S,mem_filter,mem_erase,central_mem hn,rightHalf,mem_Ioc]
    omega
  have hb : ∑ p ∈ B, pairValue n p = ∑ p ∈ A, pairValue n p := by
    refine sum_bij' (fun p _ => n-p) (fun p _ => n-p) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A,B,S,mem_filter,mem_erase,central_mem hn] at hp ⊢
      omega
    · intro p hp
      simp only [A,B,S,mem_filter,mem_erase,central_mem hn] at hp ⊢
      omega
    · intro p hp
      simp only [B,S,mem_filter,mem_erase,central_mem hn] at hp
      omega
    · intro p hp
      simp only [A,S,mem_filter,mem_erase,central_mem hn] at hp
      omega
    intro p hp
    simp only [B,S,mem_filter,mem_erase,central_mem hn] at hp
    rw [pairValue,pairValue,Nat.sub_sub_self (by omega : p ≤ n),mul_comm]
  have hx : (∑ p ∈ A, pairValue n p) + ∑ p ∈ B, pairValue n p = ∑ p ∈ S, pairValue n p :=
    sum_filter_add_sum_filter_not S (fun p => n/2 < p) _
  rw [hb,ha] at hx
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [centralMass,mul_div_cancel₀ _ hp,half_character]
  change ∑ p ∈ central n, pairValue n p = 2 * (∑ p ∈ rightHalf n, pairValue n p) + _
  rw [← sum_erase_add _ _ hc]
  change (∑ p ∈ S, pairValue n p) + pairValue n (n/2) = _
  rw [← hx,pairValue,show n-n/2 = n/2 by omega]
  ring

#print axioms whole_window
#print axioms central_mem
#print axioms half_character
#print axioms reflected_all

end ZwsAudit.Balance
end
