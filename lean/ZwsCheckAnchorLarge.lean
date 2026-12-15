import ZwsCheckAnchorBucket
import ZwsCheckFlipRows
import ZwsCheckFlipTransfer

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

theorem beyond_cube (ev : Even n) (hs : (n:ℝ)^(1/3:ℝ) < r) :
    mirrors n r ⊆ twinSet n (n/2) (5*n/8) r 0 := by
  intro p hp
  obtain ⟨h1,h2⟩ := mirror_info ev hp
  obtain ⟨hm,he⟩ := mem_filter.mp h2
  obtain ⟨hl,hu,_,_,hc⟩ := (mem_panel ev).mp hm
  have h : 1 < n-p := by omega
  have h3 : (n-p).primeFactorsList.length = 2 := by
    rcases hc with ht|ht
    · exact ht
    have hpow := least_power h (le_of_eq ht.symm)
    rw [he] at hpow
    have hh := upper_power (by decide : 0 < 3) (hpow.trans (Nat.sub_le n p))
    exact (hs.not_ge (by simpa using hh)).elim
  obtain ⟨s,hs',he'⟩ := prime_rest h h3
  exact mem_filter.mpr ⟨h1,s,hs',hs'.pos,he ▸ he'⟩

theorem large_bound (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ bases n, (n:ℝ)^(1/3:ℝ) < r →
    (r:ℝ) * gain n r ≤ 161/10 * bench n := by
  filter_upwards [Flip.rows_uniform hg (by norm_num : (0:ℝ)<1/6)
    (le_refl (1/2:ℝ)) (by norm_num : (0:ℝ)<1249/10000) (by norm_num) (by norm_num)
    (by norm_num : (0:ℝ)<1/10000), whole_window,
    logNatTop.eventually_ge_atTop (10000*log 4),eventually_ge_atTop 72]
    with n hu hw hl hn ev r hr hs
  have h1 : (∑ p ∈ mirrors n r, logWeight p) ≤ Cap.row n (n/2) (5*n/8) r 0 :=
    sum_le_sum_of_subset_of_nonneg (beyond_cube ev hs)
      (fun p _ _ => Real.log_natCast_nonneg p)
  have h2 := Flip.transfer (hw ev) (by linarith only [hl] : log 4 ≤ 1/10000 * log n)
    (by norm_num : (1249/10000:ℝ)+1/4 < 1-1/2-1/10000) hr
  have hn' := Real.log_natCast_nonneg n
  have h3 := (mul_le_mul_of_nonneg_right h2 (show 0 ≤ log n*r by positivity)).trans (hu ev r hr)
  have h4 := (gain_le (by omega) ev r).trans (mul_le_mul_of_nonneg_left h1 hn')
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg r)
  unfold Flip.coeff at h3
  linarith only [h3,h5,Hinge.bench_pos hn ev]

#print axioms beyond_cube
#print axioms large_bound

end ZwsAudit.Anchor
end
