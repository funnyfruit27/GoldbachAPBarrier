import ZwsCheckScreenedEdges

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Gate ZwsAudit.Anchor ZwsAudit.Cap
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma scaled_income (h : U ⊆ bases n) (hc : ∀ r ∈ U, (r:ℝ) * income n r ≤ T) :
    ∑ r ∈ U, income n r ≤ T * Anchor.harmonic U := by
  rw [Anchor.harmonic,mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp : (0:ℝ) < r := by exact_mod_cast (in_factors.mp (h hr)).1.pos
  rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
  exact hc r hr

def stock (n : ℕ) := ∑ r ∈ ambient n, income n r

theorem inequality (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n →
      2774/1000 * bench n < amount n (Gate.genuine n) + stock n := by
  filter_upwards [eventually_ge_atTop 72,hs,edge_income hg,far_income hg,
    Anchor.harmonic_bound,Offset.far_harmonic] with n hn hh he hf ha ht ev
  have hd : Anchor.edge n ⊆ bases n := filter_subset _ _
  have hi : Offset.far n ⊆ bases n := Subset.trans sdiff_subset (filter_subset _ _)
  have h1 := scaled_income hd fun r hr => he ev r (hd hr) (mem_filter.mp hr).2
  have h2 : (∑ r ∈ Offset.far n, income n r) ≤ 161/10 * bench n * Anchor.harmonic (Offset.far n) := by
    apply scaled_income hi
    intro r hr
    apply hf ev r (hi hr)
    have hx := (in_factors.mp (Offset.far_range n hr)).2.1
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)) hx
  have heq : ∑ r ∈ bases n, income n r = (∑ r ∈ Anchor.edge n, income n r) +
      ((∑ r ∈ Offset.far n, income n r) + stock n) := by
    rw [Offset.far,stock,ambient,sum_sdiff (Offset.active_sub (by omega : 1 ≤ n))]
    simpa only [Anchor.edge,Anchor.tail,not_le] using (sum_filter_add_sum_filter_not (bases n)
      (fun (r:ℕ) => (r:ℝ) ≤ (n:ℝ)^(17/100:ℝ)) (income n)).symm
  have hb := Hinge.bench_pos hn ev
  have h := hh ev
  rw [Input,split_supply,heq] at h
  linarith only [h,h1,h2,mul_le_mul_of_nonneg_left ha.2 hb.le,
    mul_le_mul_of_nonneg_left ht hb.le,hb]

#print axioms scaled_income
#print axioms inequality

end ZwsAudit.Screened
end
