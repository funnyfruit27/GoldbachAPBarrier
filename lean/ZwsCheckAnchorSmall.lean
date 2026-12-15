import ZwsCheckAnchorBucket
import ZwsCheckAnchorClean
import ZwsCheckAnchorCharge
import ZwsCheckBalanceCentre

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Anchor
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Gate ZwsAudit.Zero ZwsAudit.Balance
open ZwsAudit.Cap
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem clean_mirrors (hn : 1 ≤ n) (ev : Even n) (hr : r ∈ bases n) (hy : α ≤ 1/6) :
    Clean n (n/2) (5*n/8) r (level n α) (mirrors n r) := by
  refine ⟨fun _ hp => (mirror_info ev hp).1,?_⟩
  intro p hp
  have he := (mem_filter.mp (mirror_info ev hp).2).2
  refine ⟨he ▸ Nat.minFac_dvd (n-p),?_⟩
  intro q hq hz hd
  have h : q < r := by
    have h1 : (q:ℝ) ≤ (n:ℝ)^α := (Nat.cast_le.mpr hz).trans (Nat.floor_le (by positivity))
    have h2 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      hy
    exact_mod_cast lt_of_le_of_lt (h1.trans h2) (in_factors.mp hr).2.1
  exact h.not_ge (he ▸ Nat.minFac_le_of_dvd hq.two_le hd)

theorem clean_range (hg : Global) (ha : 0 < α) (hy : α ≤ 1/6) (hx : β + 2*α < 1/2)
    (hc' : (1+(1/1000:ℝ))^3 / α + 1/20 ≤ T) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ bases n, (r:ℝ) ≤ (n:ℝ)^β →
    (r:ℝ) * gain n r ≤ T * bench n := by
  obtain ⟨U,K,hK,h⟩ := clean_uniform hg (by norm_num : (0:ℝ)<1/6)
    ha (by linarith only [hx] : β + 2*α < 1)
    (by norm_num : (0:ℝ)<1/1000)
  filter_upwards [h,charge_uniform U hK.le hx
    (by norm_num : (0:ℝ)<1/20),whole_window,eventually_ge_atTop 72]
    with n hu hc hw hn ev r hr hs
  have hw' := (hw ev).1
  obtain ⟨hp,ht,_,hd⟩ := in_factors.mp hr
  have hr' : r ∈ factorsAt n (1/6) β := in_factors.mpr ⟨hp,ht,hs,hd⟩
  have ht' := hu ev hw' r hr' _ (clean_mirrors (by omega) ev hr hy)
  have hl : 0 < log n := by linarith only [hw'.high]
  have hpr : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  have hi := (gain_le (by omega) ev r).trans (mul_le_mul_of_nonneg_left ht' hl.le)
  refine (mul_le_mul_of_nonneg_left hi hpr.le).trans ?_
  rw [mul_add,mul_add]
  have he : (r:ℝ) * (log n * (Cap.budget n (n/2) (5*n/8) (1/1000) α / r)) =
      (1+(1/1000:ℝ))^3/α*bench n := by
    unfold Cap.budget bench
    field_simp
  rw [he]
  linarith only [hc ev r hs,mul_le_mul_of_nonneg_right hc' (Hinge.bench_pos hn ev).le]

#print axioms clean_mirrors
#print axioms clean_range

theorem small_bound (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ bases n, (r:ℝ) ≤ (n:ℝ)^(1/3:ℝ) →
    (r:ℝ) * gain n r ≤ 151/10 * bench n :=
  clean_range hg (by norm_num : (0:ℝ)<1/15) (by norm_num) (by norm_num) (by norm_num)

theorem edge_bound (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ bases n, (r:ℝ) ≤ (n:ℝ)^(17/100:ℝ) →
    (r:ℝ) * gain n r ≤ 64/10 * bench n :=
  clean_range hg (by norm_num : (0:ℝ)<4/25) (by norm_num) (by norm_num) (by norm_num)

#print axioms small_bound
#print axioms edge_bound

end ZwsAudit.Anchor
end
