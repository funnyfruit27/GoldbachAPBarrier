import ZwsCheckSquares
import ZwsCheckSurplus
import ZwsCheckTest

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}
open SpectralChen.Sampling
variable {X i s : ℕ}
/-! A family of actual one-way rows exceeding the published target. -/

def onlyOneWay (N m : ℕ) : Prop :=
  m ∈ middle N ∧ (N-m).Prime ∧ ¬m.Prime ∧
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r<s ∧ m=r*s ∧ N^2<r^5 ∧ N^2<s^5) ∧
    gain N m = c*b ∧ gain N (N-m) = 0 ∧ mirror N m = 0

theorem pass_once (hn : 1024 ≤ N) (lim : N ≤ 10*X) (u : thick X) (v : m∈rows X N) :
    onlyOneWay N m := by
  obtain ⟨x₁,z,r,s,j,hr,hs,l,f⟩ := narrow v
  have x₂ := (box_nat x₁).1
  have h : m∈center N := (mem_filter.mp z).1
  have b₁ := lt_of_le_of_lt (Nat.pow_le_pow_left lim 2) (u r j)
  have b₂ := lt_of_lt_of_le b₁ (Nat.pow_le_pow_left l.le 5)
  have y : ¬m.Prime := by
    intro p₁
    have p₂ := prime_iff_length.mp p₁
    have p₃ := semiprime_iff_length.mp ⟨r,s,hr,hs,f⟩
    omega
  refine ⟨z,x₂,y,⟨r,s,hr,hs,l,f,b₁,b₂⟩,?_⟩
  subst m
  obtain ⟨a₁,a₂⟩ := prime_semiprime hn hr hs b₁.le b₂.le h x₂
  rw [mirror_exact hn h,ite_eq_right (fun z => y z.1),gain,gain,
    Nat.sub_sub_self (mem_center.mp h).1.le,a₁,a₂,max_eq_left (mul_nonneg c_pos.le b_pos.le),max_self]
  exact ⟨rfl,rfl,rfl⟩

def saturated (N : ℕ) : Prop :=
  ∃ W : Finset ℕ, (∀ m∈W, onlyOneWay N m) ∧
    singularSeries N * N / (73 * Real.log N ^ 2) < (W.card:ℝ) ∧
    floorScore * H N < ∑ m∈W, gain N m ∧
    (∑ m∈W, mirror N m) = 0

theorem amplified (n : 1024 ≤ N) {W : Finset ℕ} (u : ∀ m ∈ W, onlyOneWay N m)
    (b₁ : singularSeries N * N / (73 * Real.log N ^ 2) < (W.card:ℝ)) :
    saturated N := by
  refine ⟨W,u,b₁,?_,sum_eq_zero (fun m h => (u m h).2.2.2.2.2.2)⟩
  rw [sum_congr rfl (fun m (h : m∈W) => (u m h).2.2.2.2.1),sum_const,nsmul_eq_mul]
  have z := mul_lt_mul_of_pos_right b₁ (mul_pos c_pos b_pos)
  have h := singularSeries_pos N
  have e₁ : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have k₁ := Real.log_pos e₁
  refine lt_of_le_of_lt ?_ z
  unfold floorScore H scale c b gap
  field_simp
  norm_num

theorem saturation :
    ∀ᶠ X : ℕ in atTop, ∃ N : ℕ, 6*X<N ∧ N≤10*X ∧ Even N ∧ saturated N := by
  filter_upwards [oversupply,thick_eventually,eventually_ge_atTop 1024] with X u z h
  obtain ⟨i,y,t₁⟩ := u
  have v := mem_Ioc.mp y
  have n : 1024 ≤ 2*i := by omega
  refine ⟨2*i,by omega,by omega,even_two_mul _,amplified n
    (W:=rows X (2*i)) (fun _ w => pass_once n (by omega) z w) ?_⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using t₁

#print axioms pass_once
#print axioms saturation

end ZwsAudit
end
