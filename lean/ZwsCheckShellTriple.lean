import ZwsCheckShellMix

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

def paired (n M : ℕ) := (samples (n/2) (5*n/8)).filter
  (fun p => ∃ s : ℕ, s.Prime ∧ minRoot n < s ∧ n-p = M*s)

lemma few (hu : u.Prime) (hq : q.Prime) (ht : t.Prime) :
    (u*q*t).primeFactors.card ≤ 3 := by
  have hs : (u*q*t).primeFactors ⊆ ({u,q,t}:Finset ℕ) := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [hp.dvd_mul,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hu,
      Nat.prime_dvd_prime_iff_eq hp hq,Nat.prime_dvd_prime_iff_eq hp ht] at hd
    rw [mem_insert,mem_insert,mem_singleton]
    tauto
  have h1 := card_insert_le u ({q,t}:Finset ℕ)
  have h2 := card_insert_le q ({t}:Finset ℕ)
  rw [card_singleton] at h2
  exact (card_le_card hs).trans (by omega)

lemma cube (hh : M.primeFactors.card ≤ 3) : Cap.scale M ≤ 8 := by
  unfold Cap.scale
  calc
    _ ≤ ∏ _p ∈ M.primeFactors, (2:ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have h : (1:ℝ) ≤ p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
        exact add_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr h))
      intro p hp
      have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hi := inv_le_one_of_one_le₀ (show (1:ℝ) ≤ p-1 by linarith)
      linarith
    _ ≤ 8 := by
      rw [prod_const]
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hh).trans_eq (by norm_num)

lemma scale_bound (hn : 1 ≤ n) (hp : p ∈ paired n M) :
    (M:ℝ) ≤ (n:ℝ)^(3/4:ℝ) := by
  obtain ⟨_,s,_,hs,he⟩ := mem_filter.mp hp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : (n:ℝ)^(1/4:ℝ) < s := (Nat.floor_lt (by positivity)).mp hs
  have h2 : (M:ℝ) * s ≤ n := by exact_mod_cast (he ▸ Nat.sub_le n p : M*s ≤ n)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^(1/4:ℝ))
  rw [← Real.rpow_add hn',show (3/4+1/4:ℝ)=1 by norm_num,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg M)).trans h2

lemma exchange (hw : Window n (n/2) (5*n/8)) (hM : 1 ≤ M)
    (hp : p ∈ paired n M) :
    (n-p)/M ∈ Flip.pairs n (n/2) (5*n/8) (minRoot n) M ∧
      n-M*((n-p)/M) = p ∧ log n / 4 ≤ log ((n-p)/M:ℕ) := by
  obtain ⟨hp,s,hs,h1,h2⟩ := mem_filter.mp hp
  have hp1 := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hp2 : p ≤ n := by omega
  have h3 : n-M*s = p := by rw [← h2,Nat.sub_sub_self hp2]
  have h4 : s ∈ zone n (n/2) (5*n/8) (minRoot n) M := by
    rw [in_zone hw hM,h3]
    exact ⟨h1,by omega,(mem_filter.mp hp).1⟩
  rw [h2,Nat.mul_div_cancel_left _ hM]
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h4,?_⟩,hs,?_⟩,h3,?_⟩
  · rw [h3];exact sample_good hw hp
  · rw [h3];exact (mem_filter.mp hp).2
  have hn : (0:ℝ)<n := by exact_mod_cast (by have := hw.large; omega : 0<n)
  have hx : (n:ℝ)^(1/4:ℝ) < s := (Nat.floor_lt (by positivity)).mp h1
  have ht := Real.log_lt_log (by positivity) hx
  rw [Real.log_rpow hn] at ht
  linarith

#print axioms few
#print axioms cube
#print axioms scale_bound
#print axioms exchange

lemma shift_bound (hw : Window n (n/2) (5*n/8)) (hM : 1 ≤ M) :
    ((paired n M).card:ℝ) * (log n / 4) ≤ weightedLine n M := by
  let f : ℕ → ℕ := fun p => (n-p)/M
  have hi : Set.InjOn f ↑(paired n M) := by
    intro p hp q hq he
    exact (exchange hw hM hp).2.1.symm.trans
      ((congrArg (fun s => n-M*s) he).trans (exchange hw hM hq).2.1)
  have hu : (paired n M).image f ⊆ Flip.pairs n (n/2) (5*n/8) (minRoot n) M := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact (exchange hw hM hp).1
  unfold weightedLine sumPr
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun s _ _ => Real.log_natCast_nonneg _))
  rw [sum_image hi]
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s:=paired n M) (f:=fun _ => log n / 4) (g:=fun p => log (f p))
      (fun p hp => (exchange hw hM hp).2.2)

theorem two_prime (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ M : ℕ, 1 ≤ M → M.Coprime n →
      M.primeFactors.card ≤ 3 →
      ((paired n M).card:ℝ)*log n^2 ≤ 50000 * bench n / M := by
  filter_upwards [whole_window,bounded_lines hg,eventually_ge_atTop 72] with n hw h hn ev M hM hc hm
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hb := Hinge.bench_pos hn ev
  rcases (paired n M).eq_empty_or_nonempty with ht|⟨p,hp⟩
  · rw [ht,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have hw' := (hw ev).1
  have h1 := shift_bound hw' hM
  have h2 := h ev M ⟨hM,hc,scale_bound (by omega) hp⟩ (cube hm)
  have hl : 0 < log n := by linarith only [hw'.high]
  rw [le_div_iff₀ hM']
  linarith only [mul_le_mul_of_nonneg_right h1 (mul_pos hl hM').le,h2,hb]

#print axioms shift_bound
#print axioms two_prime

end ZwsAudit.Shell
end
