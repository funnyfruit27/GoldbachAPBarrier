import ZwsCheckScore

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! A bidirectional test removes every semiprime, preserving the true pairs. -/

def gain (N m : ℕ) : ℝ := max (score (reflectedWaves N) m (N-m)) 0
def mirror (N m : ℕ) := min (gain N m) (gain N (N-m))
def middle (N : ℕ) := (center N).filter (fun m => 3*N ≤ 8*m ∧ 8*m ≤ 5*N)
def hits (N : ℕ) := (middle N).filter (fun m => m.Prime ∧ (N-m).Prime)
def both (N : ℕ) := ∑ m ∈ middle N, mirror N m
def total (N : ℕ) := ∑ m ∈ center N, gain N m

theorem mirror_exact (n : 1024 ≤ N) (h : m ∈ center N) :
    mirror N m = if m.Prime ∧ (N-m).Prime then c*b else 0 := by
  have u : N-(N-m) = m := Nat.sub_sub_self (mem_center.mp h).1.le
  unfold mirror gain
  rw [u]
  by_cases hp : m.Prime
  · by_cases hy : (N-m).Prime
    · obtain ⟨z,v⟩ := true_pair n h hp hy
      rw [ite_eq_left ⟨hp,hy⟩,z,v,max_eq_left (mul_nonneg c_pos.le b_pos.le),min_self]
    · have k := nonpositive n h (fun h => hy h.2)
      rw [ite_eq_right (fun h => hy h.2),max_eq_right k,min_eq_left (le_max_right ..)]
  · have k := nonpositive n (reflect_center h) (fun f => hp (u ▸ f.2))
    rw [u] at k
    rw [ite_eq_right (fun h => hp h.1),max_eq_right k,min_eq_right (le_max_right ..)]

theorem paired (n : 1024 ≤ N) : both N = (hits N).card * (c*b) := by
  unfold both hits
  rw [sum_congr rfl (fun i (h : i ∈ middle N) => mirror_exact n (mem_filter.mp h).1),
      ←sum_filter,sum_const,nsmul_eq_mul]

theorem bidirectional (N : ℕ) :
    both N = (∑ m ∈ middle N, gain N m) -
      (∑ m ∈ middle N, |gain N m - gain N (N-m)|) / 2 := by
  have closed {m : ℕ} (h : m∈middle N) : N-m∈middle N := by
    obtain ⟨h,j,k⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨reflect_center h,by omega,by omega⟩
  have invol {m : ℕ} (h : m∈middle N) : N-(N-m)=m :=
    Nat.sub_sub_self (mem_center.mp (mem_filter.mp h).1).1.le
  have eq : (∑ m ∈ middle N, gain N (N-m)) = ∑ m ∈ middle N, gain N m :=
    sum_bij' (fun m _ => N-m) (fun m _ => N-m) (fun _ a => closed a) (fun _ a => closed a)
      (fun _ a => invol a) (fun _ a => invol a) (fun _ _ => rfl)
  have f : 2*both N = (∑ m ∈ middle N, gain N m) + (∑ m ∈ middle N, gain N (N-m)) -
      (∑ m ∈ middle N, |gain N m - gain N (N-m)|) := by
    unfold both mirror
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases le_total (gain N i) (gain N (N-i)) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)];ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
  linarith only [eq,f]

theorem net_to_total (N : ℕ) :
    (reflectedWaves N).net N (H N) ≤ total N / H N := by
  rw [score_sum]
  apply div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => le_max_left _ _))
  have z := singularSeries_pos N
  unfold H scale
  positivity

#print axioms mirror_exact
#print axioms paired
#print axioms bidirectional
#print axioms net_to_total

end ZwsAudit
end
