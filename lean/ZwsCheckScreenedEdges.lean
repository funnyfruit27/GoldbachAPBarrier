import ZwsCheckScreenedPool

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

theorem clean_locations (hn : 1 ≤ n) (hr : r ∈ bases n) (hy : α ≤ 1/6) :
    Clean n (n/2) (5*n/8) r (Cap.level n α) (locations n r) := by
  refine ⟨fun _ hp => (place_info hp).1,?_⟩
  intro p hp
  have he := (mem_filter.mp (place_info hp).2).2
  refine ⟨he ▸ Nat.minFac_dvd (n-p),?_⟩
  intro q hq hz hd
  have h : q < r := by
    have h1 : (q:ℝ) ≤ (n:ℝ)^α := (Nat.cast_le.mpr hz).trans (Nat.floor_le (by positivity))
    have h2 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      hy
    exact_mod_cast lt_of_le_of_lt (h1.trans h2) (in_factors.mp hr).2.1
  exact h.not_ge (he ▸ Nat.minFac_le_of_dvd hq.two_le hd)

theorem clean_any (hg : Global) (ha : 0 < α) (hy : α ≤ 1/6) (hx : β + 2*α < 1/2)
    (hc' : (1+(1/1000:ℝ))^3 / α + 1/20 ≤ T) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ bases n, (r:ℝ) ≤ (n:ℝ)^β →
    (r:ℝ) * income n r ≤ T * bench n := by
  obtain ⟨U,K,hK,h⟩ := clean_uniform hg (by norm_num : (0:ℝ)<1/6)
    ha (by linarith only [hx] : β + 2*α < 1)
    (by norm_num : (0:ℝ)<1/1000)
  filter_upwards [h,charge_uniform U hK.le hx
    (by norm_num : (0:ℝ)<1/20),whole_window,eventually_ge_atTop 72]
    with n hu hc hw hn ev r hr hs
  have hw' := (hw ev).1
  obtain ⟨hp,ht,_,hd⟩ := in_factors.mp hr
  have hr' : r ∈ factorsAt n (1/6) β := in_factors.mpr ⟨hp,ht,hs,hd⟩
  have ht' := hu ev hw' r hr' _ (clean_locations (by omega) hr hy)
  have hl : 0 < log n := by linarith only [hw'.high]
  have hpr : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  have hi := (income_sum n r).le.trans (mul_le_mul_of_nonneg_left ht' hl.le)
  refine (mul_le_mul_of_nonneg_left hi hpr.le).trans ?_
  rw [mul_add,mul_add]
  have he : (r:ℝ) * (log n * (Cap.budget n (n/2) (5*n/8) (1/1000) α / r)) =
      (1+(1/1000:ℝ))^3/α*bench n := by
    unfold Cap.budget bench
    field_simp
  rw [he]
  linarith only [hc ev r hs,mul_le_mul_of_nonneg_right hc' (Hinge.bench_pos hn ev).le]

theorem edge_income (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ bases n, (r:ℝ) ≤ (n:ℝ)^(17/100:ℝ) →
    (r:ℝ) * income n r ≤ 64/10 * bench n :=
  clean_any hg (by norm_num : (0:ℝ)<4/25) (by norm_num) (by norm_num) (by norm_num)

theorem past_cube (hs : (n:ℝ)^(1/3:ℝ) < r) :
    locations n r ⊆ twinSet n (n/2) (5*n/8) r 0 := by
  intro p hp
  obtain ⟨h1,h2⟩ := place_info hp
  obtain ⟨hm,he⟩ := mem_filter.mp h2
  obtain ⟨hm,hp'⟩ := mem_filter.mp hm
  have h := (pool_info hm).1
  have hc := at_least_two h hp'
  have h3 : (n-p).primeFactorsList.length = 2 := by
    by_contra ht
    have hpow := least_power h (by omega : 3 ≤ (n-p).primeFactorsList.length)
    rw [he] at hpow
    have hh := upper_power (by decide : 0 < 3) (hpow.trans (Nat.sub_le n p))
    exact (hs.not_ge (by simpa using hh)).elim
  obtain ⟨s,hs',he'⟩ := prime_rest h h3
  exact mem_filter.mpr ⟨h1,s,hs',hs'.pos,he ▸ he'⟩

theorem far_income (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ bases n, (n:ℝ)^(1/3:ℝ) < r →
    (r:ℝ) * income n r ≤ 161/10 * bench n := by
  filter_upwards [Flip.rows_uniform hg (by norm_num : (0:ℝ)<1/6)
    (le_refl (1/2:ℝ)) (by norm_num : (0:ℝ)<1249/10000) (by norm_num) (by norm_num)
    (by norm_num : (0:ℝ)<1/10000), whole_window,
    logNatTop.eventually_ge_atTop (10000*log 4),eventually_ge_atTop 72]
    with n hu hw hl hn ev r hr hs
  have h1 : (∑ p ∈ locations n r, logWeight p) ≤ Cap.row n (n/2) (5*n/8) r 0 :=
    sum_le_sum_of_subset_of_nonneg (past_cube hs)
      (fun p _ _ => Real.log_natCast_nonneg p)
  have h2 := Flip.transfer (hw ev) (by linarith only [hl] : log 4 ≤ 1/10000 * log n)
    (by norm_num : (1249/10000:ℝ)+1/4 < 1-1/2-1/10000) hr
  have hn' := Real.log_natCast_nonneg n
  have h3 := (mul_le_mul_of_nonneg_right h2 (show 0 ≤ log n*r by positivity)).trans (hu ev r hr)
  have h4 := (income_sum n r).le.trans (mul_le_mul_of_nonneg_left h1 hn')
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg r)
  unfold Flip.coeff at h3
  linarith only [h3,h5,Hinge.bench_pos hn ev]

#print axioms clean_locations
#print axioms edge_income
#print axioms past_cube
#print axioms far_income

end ZwsAudit.Screened
end
