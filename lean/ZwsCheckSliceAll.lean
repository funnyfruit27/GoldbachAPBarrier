import ZwsCheckSliceCost

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}

def grades (δ : ℝ) := range ⌊1/δ⌋₊

theorem grade_exists (hx : 4 ≤ x) (hd : 0 < δ) (hm : m ∈ full x δ) :
    Grid.rank m - 1 ∈ grades δ ∧ Grid.rank m = (Grid.rank m - 1)+1 := by
  have hi := mem_Icc.mp (mem_filter.mp hm).1
  have hk : Grid.rank m ≠ 0 := by
    intro h
    have h0 := Nat.prod_primeFactorsList (full_info hm).1.ne'
    rw [List.length_eq_zero_iff.mp h, List.prod_nil] at h0
    omega
  let d := Grid.rank m - 1
  have hr : Grid.rank m = d+1 := by unfold d;omega
  obtain ⟨v,_,hp,hv⟩ := Grid.canonical (full_info hm).1 hr
  change num v = m at hv
  have ha := plain_coords hx hd (v:=v) hp (hv.symm ▸ hm)
  have hb := sum_le_sum (s:=univ) (fun i _ => ha.1 i)
  rw [ha.2.1,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hb
  have h1 := Nat.le_floor ((le_div_iff₀ hd).mpr hb)
  exact ⟨mem_range.mpr (show d < _ from h1),hr⟩

theorem decompose_all (hx : 4 ≤ x) (hd : 0 < δ) (w : ℕ → ℝ) :
    log (2*x:ℕ) * (∑ m ∈ full x δ, w m * theta (2*x-m)) =
      ∑ i ∈ grades δ, reflected x i δ w := by
  unfold reflected layer
  rw [← mul_sum]
  congr 1
  have h : ∀ m ∈ full x δ, Grid.rank m - 1 ∈ grades δ :=
    fun m hm => (grade_exists hx hd hm).1
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun i _ => ?_
  have he : (full x δ).filter (fun m => Grid.rank m-1=i) =
      (full x δ).filter (fun m => Grid.rank m=i+1) := by
    apply filter_congr
    intro m hm
    have := (grade_exists hx hd hm).2
    omega
  rw [he]

theorem exact_center (hx : 8 ≤ x) (w : ℕ → ℝ) :
    (∑ m ∈ Grid.mid (2*x) δ, w m * theta (2*x-m)) =
      ∑ m ∈ full x δ, w m * theta (2*x-m) := by
  symm
  refine sum_subset ?_ ?_
  · intro m hm
    obtain ⟨hi,h1⟩ := mem_filter.mp hm
    have := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h1⟩
  intro m hm hn
  obtain ⟨hi,h1⟩ := mem_filter.mp hm
  have := mem_Icc.mp hi
  have h : ¬ (3*x/4+1 ≤ m ∧ m ≤ x-1) := fun hh => hn (mem_filter.mpr ⟨mem_Icc.mpr hh,h1⟩)
  have hp : ¬(2*x-m).Prime := by
    intro hp
    have h5 : 5 ∣ 2*x-m := ⟨x/4,by omega⟩
    rcases (Nat.dvd_prime hp).mp h5 with h2|h2 <;> omega
  rw [theta,ite_eq_right hp,mul_zero]

#print axioms grade_exists
#print axioms decompose_all
#print axioms exact_center

end ZwsAudit.Slice
end
