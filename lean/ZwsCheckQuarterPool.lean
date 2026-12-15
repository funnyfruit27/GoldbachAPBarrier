import ZwsCheckQuarterData

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quarter
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def activeMass (n : ℕ) := ∑ r ∈ line n, income n r
def high (n : ℕ) :=
  (line n).filter (fun (r:ℕ) => 1/2 * bench n < r * income n r)

lemma least (hm : m ∈ pool n) (hp : ¬m.Prime) : m.minFac ∈ mid n := by
  have h1 : m ∈ Screened.composite n := mem_filter.mpr ⟨pool_sub n hm,hp⟩
  obtain ⟨h2,_,h3,h4⟩ := Cap.in_factors.mp (least_base h1)
  exact Cap.in_factors.mpr ⟨h2,above hm,h3,h4⟩

lemma full_supply (n : ℕ) :
    Gate.amount n (pool n) ≤ Gate.amount n (Gate.genuine n) + ∑ r ∈ mid n, income n r := by
  rw [← prime_branch]
  have h1 : (pool n).filter Nat.Prime ⊆ (Gate.pool n).filter Nat.Prime :=
    filter_subset_filter _ (pool_sub n)
  have h2 : (pool n).filter (fun m => ¬m.Prime) ⊆ Screened.composite n :=
    filter_subset_filter _ (pool_sub n)
  unfold income portion Gate.amount
  rw [← mul_sum,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg n)
  rw [← sum_filter_add_sum_filter_not (pool n) Nat.Prime]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg h1 (fun _ _ _ => Positive.theta_nn _)) ?_
  simp only [sum_filter (s := Screened.composite n)]
  rw [sum_comm (s:=mid n)]
  refine le_trans (b := ∑ m ∈ (pool n).filter (fun m => ¬m.Prime),
    ∑ r ∈ mid n, if m.minFac = r then theta (n-m) else 0) ?_ ?_
  · refine sum_le_sum fun m hm => ?_
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    simp [least hm hp]
  · exact sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ =>
      sum_nonneg fun _ _ => by split <;> first | exact Positive.theta_nn _ | exact le_rfl

lemma rim_price (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (∑ r ∈ rim n, income n r) ≤ 33/1000 * bench n := by
  filter_upwards [far_income hg,Offset.far_harmonic,eventually_ge_atTop 72] with n hf ht hn ev
  have hs := rim_sub (by omega : 1 ≤ n)
  have hsub : rim n ⊆ Anchor.bases n :=
    hs.trans (Subset.trans sdiff_subset (filter_subset _ _))
  have h1 : (∑ r ∈ rim n, income n r) ≤ 161/10 * bench n * Anchor.harmonic (rim n) := by
    apply scaled_income hsub
    intro r hr
    apply hf ev r (hsub hr)
    have hx := (Cap.in_factors.mp (Offset.far_range n (hs hr))).2.1
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)) hx
  have hb := Hinge.bench_pos hn ev
  linarith only [h1,hb,mul_le_mul_of_nonneg_left ((Anchor.harm_le hs).trans ht) hb.le]

theorem lower (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n →
      387/1000 * bench n ≤ Gate.amount n (Gate.genuine n) + activeMass n := by
  filter_upwards [hs,rim_price hg,eventually_ge_atTop 1] with n hh hp hn ev
  have h := (show 21/50 * bench n ≤ Gate.amount n (pool n) from hh ev).trans (full_supply n)
  rw [← sum_sdiff (line_mid hn)] at h
  unfold activeMass
  have h1 := hp ev
  unfold rim at h1
  linarith only [h,h1]

#print axioms least
#print axioms full_supply
#print axioms rim_price
#print axioms lower

end ZwsAudit.Quarter
end
