import ZwsCheckFlipRows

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

def keyLevel (n : ℕ) := Cap.level n (1/20)
def minRoot (n : ℕ) := Cap.level n (1/4)
def within (n M : ℕ) :=
  1 ≤ M ∧ M.Coprime n ∧ (M:ℝ) ≤ (n:ℝ)^(3/4:ℝ)

lemma empty_primes : primes ∅ := fun _ h => (notMem_empty _ h).elim
lemma empty_close : closeProduct ∅ 7 := by
  have h := sigma_ge (n:=2) le_rfl (by norm_num)
  rw [sigma,Nat.prime_two.primeFactors] at h
  rw [show ({2}:Finset ℕ).filter (fun p => 2 < p) = ∅ by decide,prod_empty,mul_one] at h
  rw [closeProduct,prod_empty]
  linarith only [h]

lemma enough (hn : 1 ≤ n) (hm : within n M) :
    minRoot n ≤ n / M := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : (minRoot n:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
  have h1 := mul_le_mul h hm.2.2 (Nat.cast_nonneg M) (by positivity)
  rw [← Real.rpow_add hn',show (1/4+3/4:ℝ)=1 by norm_num,Real.rpow_one] at h1
  exact (Nat.le_div_iff_mul_le hm.1).mpr (by exact_mod_cast h1)

lemma fit (hn : 1 ≤ n) : keyLevel n * keyLevel n ≤ minRoot n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h : (keyLevel n:ℝ) ≤ (n:ℝ)^(1/20:ℝ) := Nat.floor_le (by positivity)
  apply Nat.le_floor
  rw [Nat.cast_mul]
  refine (mul_le_mul h h (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le hn')]
  apply Real.rpow_le_rpow_of_exponent_le hn'
  norm_num

theorem available (h : GoodTheta C) (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b → ∀ {M : ℕ}, within n M →
      Can n a b (minRoot n) M (keyLevel n) (sieve ∅ n) C ∧ keyLevel n ≤ a := by
  filter_upwards [prices,eventually_ge_atTop 1,
    (large_level (by norm_num : (0:ℝ)<1/20)).eventually (eventually_ge_atTop 1),
    (large_level (by norm_num : (0:ℝ)<1/4)).eventually (eventually_ge_atTop 2),
    (logNatTop.comp (large_level (by norm_num : (0:ℝ)<1/4))).eventually
      (eventually_ge_atTop 1)] with n h1 hn ht hu hl ev a b hw M hm
  have h2 : minRoot n ≤ n := (enough hn hm).trans (Nat.div_le_self n M)
  have h3 : 1 ≤ log (n/M:ℕ) := le_trans hl (Real.log_le_log
    (by exact_mod_cast (by omega : 0 < Cap.level n (1/4))) (Nat.cast_le.mpr (enough hn hm)))
  have hs : sieve ∅ n = ∅ := by simp [sieve]
  rw [hs]
  exact ⟨⟨hw,ev,h,h1,hc,hm.1,hm.2.1,ht,empty_primes,
    fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim,hu,h2,h3,
    by simpa [modulus] using fit hn⟩,
    Nat.floor_le_of_le (Hinge.root_range hw (by norm_num : (1/20:ℝ)≤1/2))⟩

#print axioms empty_close
#print axioms enough
#print axioms fit
#print axioms available

end ZwsAudit.Shell
end
