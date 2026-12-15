import ZwsCheckScreenedLine

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma scale_error (K : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^right * (log n * (K*apErr n)) ≤ (n:ℝ)/10000000 := by
  filter_upwards [eventually_ge_atTop 1,slow (10000000*K) 3
    (by norm_num : (0:ℝ)<1/10000)] with n hn hh
  have hn1 : (0:ℝ) < n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ)^(right+1/2) by positivity)
  rw [← Real.rpow_add hn1,show right+1/2+1/10000=1 by norm_num [right],
    Real.rpow_one,Real.rpow_add hn1,← Real.sqrt_eq_rpow] at h
  unfold apErr
  linarith only [h]

theorem total_upper (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → screenTotal n ≤ 271/100 * bench n := by
  obtain ⟨K,hK,h⟩ := Balance.rows hg
  filter_upwards [eventually_ge_atTop 72,logNatTop.eventually_ge_atTop 8,
    scale_error K,ambient_bound,budget hg] with n hn hl hs ha hb ev
  have hw : Window n (n/2) (5*n/8) := by
    have he := even_iff_two_dvd.mp ev
    exact ⟨by omega,hl,by omega,by omega,by omega⟩
  have hl' : 0 < log n := by linarith
  have hc : 0 ≤ K*apErr n := by unfold apErr;positivity
  have h1 := (abs_le.mp (error hw (h hw) hc le_rfl ha.1)).2
  have h2 := (abs_le.mp (error hw (h hw) hc (show left ≤ right by norm_num [left,right]) ha.1)).1
  have h3 := mul_le_mul_of_nonneg_left (hb ev) (expected_range hw).1
  rw [← price_eq hl',mul_sub,← mul_assoc,← bench,width_exact] at h3
  rw [screenTotal,div_le_iff₀ width_pos,width_exact]
  linarith only [h1,h2,h3,hs,size_budget hn ev,bench_pos hn ev]

#print axioms scale_error
#print axioms total_upper

end ZwsAudit.Screened
end
