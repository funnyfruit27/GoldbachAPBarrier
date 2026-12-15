import ZwsCheckClean

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

def left (n : ℕ) := (3*n-1)/8
def right (n : ℕ) := 5*n/8
def slice (n : ℕ) := Ioc (left n) (right n)
def logMass (n : ℕ) := ∑ i ∈ slice n, actual n i
def unweighted (n : ℕ) := ((hits n).card:ℝ)*Real.log n^2

theorem mem_slice (hn : 1≤n) : p ∈ slice n ↔ 3*n ≤ 8*p ∧ 8*p ≤ 5*n := by
  rw [slice,mem_Ioc,left,right]
  omega

theorem slice_bounds (hn : 1≤n) : left n ≤ right n ∧ right n < n ∧
    (n:ℝ)/4-1 ≤ ((right n-left n:ℕ):ℝ) ∧ ((right n-left n:ℕ):ℝ) ≤ (n:ℝ)/4+1 := by
  unfold left right
  refine ⟨by omega,by omega,?_,?_⟩
  · have h : (n:ℝ) ≤ 4*((5*n/8 - (3*n-1)/8:ℕ):ℝ)+4 := by
      exact_mod_cast (show n ≤ 4*(5*n/8 - (3*n-1)/8)+4 by omega)
    linarith only [h]
  · have h : 4*((5*n/8 - (3*n-1)/8:ℕ):ℝ) ≤ (n:ℝ)+4 := by
      exact_mod_cast (show 4*(5*n/8 - (3*n-1)/8) ≤ n+4 by omega)
    linarith only [h]

theorem hits_on_slice (hn : 1≤n) :
    hits n = (slice n).filter (fun p => p.Prime ∧ (n-p).Prime ∧ p ≠ n-p) := by
  ext i
  constructor
  · intro hi
    obtain ⟨u,v,r⟩ := mem_filter.mp hi
    obtain ⟨e,t,g⟩ := mem_filter.mp u
    have k := (mem_center.mp e).2.2.2
    have w : i.Coprime (i+(n-i)) := by
      rwa [Nat.add_sub_of_le (by omega : i ≤ n)]
    rw [Nat.coprime_comm,Nat.coprime_self_add_left] at w
    exact mem_filter.mpr ⟨(mem_slice hn).mpr ⟨t,g⟩,v,r,(Nat.coprime_primes v r).mp w.symm⟩
  · intro hi
    obtain ⟨u,v,r,z⟩ := mem_filter.mp hi
    have h := (mem_slice hn).mp u
    have k : i.Coprime (i+(n-i)) := by
      rw [Nat.coprime_comm,Nat.coprime_self_add_left]
      exact ((Nat.coprime_primes v r).mpr z).symm
    rw [Nat.add_sub_of_le (by omega : i ≤ n)] at k
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_center.mpr
      ⟨by omega,by omega,by omega,k⟩,h⟩,v,r⟩

theorem sum_hits (hn : 1≤n) :
    logMass n = ∑ i ∈ hits n, Real.log i * Real.log (n-i : ℕ) := by
  rw [logMass,hits_on_slice hn,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases x : i = n-i
  · rw [actual,ite_eq_left x,ite_eq_right (by tauto : ¬ (i.Prime ∧ (n-i).Prime ∧ i ≠ n-i))]
  · by_cases u : i.Prime <;> by_cases v : (n-i).Prime <;> simp [actual,theta,x,u,v]

theorem both_logs (hn : 1≤n) (w : p ∈ hits n) :
    (Real.log n - 2 ≤ Real.log p ∧ Real.log p ≤ Real.log n) ∧
    (Real.log n - 2 ≤ Real.log (n-p : ℕ) ∧ Real.log (n-p : ℕ) ≤ Real.log n) := by
  have s := (mem_slice hn).mp (mem_filter.mp ((hits_on_slice hn) ▸ w :
    p ∈ (slice n).filter (fun i => i.Prime ∧ (n-i).Prime ∧ i ≠ n-i))).1
  have z (i : ℕ) (u : i ≤ n) (v : n ≤ 3*i) :
      Real.log n - 2 ≤ Real.log i ∧ Real.log i ≤ Real.log n := by
    have j : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
    have j₀ : 0 < (n:ℝ) := by exact_mod_cast hn
    have r := Real.log_le_log j₀ (show (n:ℝ) ≤ 3*i by exact_mod_cast v)
    rw [Real.log_mul (by norm_num) j.ne'] at r
    exact ⟨by linarith only [r,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)],
      Real.log_le_log j (by exact_mod_cast u)⟩
  exact ⟨z p (by omega) (by omega),z (n-p) (by omega) (by omega)⟩

theorem counts_vs_logs (hn : 1≤n) (l : 2 ≤ Real.log n) :
    logMass n ≤ unweighted n ∧
    (Real.log n-4)*unweighted n ≤ Real.log n * logMass n := by
  have ll : 0 ≤ Real.log n := by linarith
  have r : 0 ≤ Real.log n - 2 := by linarith
  have w : unweighted n = ∑ _i ∈ hits n, Real.log n^2 := by
    rw [unweighted,sum_const,nsmul_eq_mul]
  rw [sum_hits hn,w,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro i hi
    have h := both_logs hn hi
    rw [sq]
    exact mul_le_mul h.1.2 h.2.2 (r.trans h.2.1) ll
  · apply sum_le_sum
    intro i hi
    have h := both_logs hn hi
    have k := mul_le_mul h.1.1 h.2.1 r (r.trans h.1.1)
    linarith only [mul_le_mul_of_nonneg_left k ll,ll]

#print axioms hits_on_slice
#print axioms counts_vs_logs

end ZwsAudit.Windows
end
