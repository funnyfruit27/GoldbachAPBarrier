import ZwsCheckShellSetup

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Shell
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open SpectralChen.Wave ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Flip
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem fee_small (U : Finset ℕ) (hk : 0 ≤ C) (hx : T ≤ 1)
    (ha : 4*α+T < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ (n:ℝ)^T →
      Flip.amount n U C α r * (Real.log n * r) ≤ ε * bench n := by
  let β := 2*α+(1+T)/2
  let J' : ℝ := 2^U.card*(1+2*C)
  have hb : 0 < 1-β := by unfold β;linarith
  filter_upwards [Hinge.slow (9*J'/ε) 5 hb,eventually_ge_atTop 72,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hs hn hl ev r hr hx'
  have hn' : 1 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  have ht := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)^β)
  rw [← Real.rpow_add hn0,sub_add_cancel,Real.rpow_one,div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_le_iff₀ he] at ht
  have hu : r ≤ n := by
    have hr' : (r:ℝ) ≤ n := hx'.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn' : 1 ≤ (n:ℝ)) (show T ≤ 1 by linarith))
    exact_mod_cast hr'
  have h := fee hn' hl hr hu hx' hk U α
  unfold β J' at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (Hinge.size_budget hn ev) he.le,
    mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)]

theorem mix (hl : 0 < Real.log n) (ev : Even n) (hn : 72 ≤ n)
    (ha : 0 < α) (he : 0 < ε) (hs : Cap.scale r ≤ 1+ε)
    (hw : width n (n/2) (5*n/8) u r * r ≤ (1+ε)*expected (n/2) (5*n/8))
    (hc : C * (Real.log n * r) ≤ ε * bench n) :
    (width n (n/2) (5*n/8) u r * ((1+ε)*sigma n*Cap.scale r) /
      (α*Real.log n) + C)*(Real.log n*r) ≤ Flip.coeff α ε * bench n := by
  have he1 : 0 ≤ sigma n := zero_le_one.trans (sigma_ge (by omega) ev)
  have h1 : 0 ≤ sigma n*Cap.scale r := mul_nonneg he1 (scale_nn r)
  have h2 := mul_le_mul_of_nonneg_right hw h1
  have h3 : 0 ≤ expected (n/2) (5*n/8) := le_trans (by positivity) (mid_width hn)
  have h4 := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (1+ε) * expected (n/2) (5*n/8)*sigma n by positivity)
  rw [Flip.coeff,add_mul,add_mul (_ / α) ε]
  refine add_le_add ?_ hc
  rw [bench]
  field_simp
  linarith only [h2,h4]

theorem zone_bound :
    ∀ᶠ n : ℕ in atTop, Window n (n/2) (5*n/8) → ∀ {M : ℕ}, within n M → ∀ u : ℕ,
        width n (n/2) (5*n/8) u M * M ≤ (1+(7:ℝ))*expected (n/2) (5*n/8) := by
  filter_upwards [powers_enough (by norm_num : (0:ℝ)<1/4) 9,eventually_ge_atTop 72]
    with n h hn hw M hm u
  have h1 := Repeat.width_add hw hm.1 u
  have h2 : width n (n/2) (5*n/8) u M * M ≤ expected (n/2) (5*n/8) + M := by
    rw [width,expected,← Nat.cast_sub hw.sorted]
    exact_mod_cast h1
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)^(3/4:ℝ) by positivity)
  rw [← Real.rpow_add hn',show (1/4+3/4:ℝ)=1 by norm_num,Real.rpow_one] at ht
  linarith only [ht,hm.2.2,h2,mid_width hn,Nat.cast_nonneg (α:=ℝ) n]

#print axioms fee_small
#print axioms mix
#print axioms zone_bound

def weightedLine (n M : ℕ) := sumPr n (n/2) (5*n/8) (minRoot n) M

theorem bounded_lines (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ M : ℕ, within n M → Cap.scale M ≤ 8 →
      weightedLine n M * (log n * M) ≤ 10247 * bench n := by
  obtain ⟨K,hK,h⟩ := theta_row hg
  filter_upwards [whole_window,available h hK.le,zone_bound,
    fee_small ∅ hK.le (by norm_num : (3/4:ℝ) ≤ 1) (by norm_num : 4*(1/20:ℝ)+3/4<1)
      (by norm_num : (0:ℝ)<7),eventually_ge_atTop 72]
    with n hw ha hb hc hn ev M hm hs
  have hw' := (hw ev).1
  obtain ⟨h1,h2⟩ := ha ev hw' hm
  have h3 := switched h1 (fun q hq => (notMem_empty _ ((pre_subset ∅ n) hq)).elim) h2
  have h4 := main_bound h1 empty_primes empty_close rfl (by norm_num : (0:ℝ)<1/20)
  have hl : 0 < log n := by linarith only [hw'.high]
  have h5 := mix hl ev hn (by norm_num : (0:ℝ)<1/20) (by norm_num : (0:ℝ)<7)
    (show Cap.scale M ≤ 1+7 by linarith only [hs]) (hb hw' hm (minRoot n))
    (hc ev M hm.1 hm.2.2)
  rw [show Flip.coeff (1/20) 7 = 10247 by norm_num [Flip.coeff]] at h5
  have he : Cap.errors n (keyLevel n) (sieve ∅ n) (lineE n M K) = Flip.amount n ∅ K (1/20) M := by
    simp [Flip.amount,Cap.errors,expense,sieve,keyLevel]
  rw [he] at h3
  exact (mul_le_mul_of_nonneg_right
    (h3.trans (add_le_add_left h4 _)) (by positivity : 0 ≤ log n * M)).trans h5

#print axioms bounded_lines

end ZwsAudit.Shell
end
