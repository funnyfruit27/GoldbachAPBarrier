import ZwsCheckQuintShort
import ZwsCheckRiseLift

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma wave_le (hm : 1 < m) : (Wave.lengths m m).sum ≤ 1 := by
  rw [(factor_perm m m).sum_eq,Finset.sum_map_toList]
  have h := Screened.log_prod m (U:=m.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  change coordinate m (∏ p ∈ m.primeFactors, p) = ∑ p ∈ m.primeFactors, coordinate m p at h
  rw [← h,coordinate]
  have hl : 0 < log m := log_pos (by exact_mod_cast hm)
  have hp : 0 < ∏ p ∈ m.primeFactors, p := prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
  rw [div_le_iff₀ hl,one_mul]
  exact log_le_log (by positivity) (Nat.cast_le.mpr
    (Nat.le_of_dvd (by omega : 0 < m) m.prod_primeFactors_dvd))

lemma large_diff {l : List ℝ} (hh : ∀ x ∈ l, 0 ≤ x) (hr : 7 ≤ l.length) (hz : l.sum ≤ 1)
    (he : α ∈ l) (ha : 1/2 ≤ α) : Wave.diff quintic l (1/2) = 0 := by
  let r := l.erase α
  have h : l.Perm (α::r) := List.perm_cons_erase he
  have hu : ∀ x ∈ r, 0 ≤ x := fun x hx => hh _ (h.mem_iff.mpr (List.mem_cons_of_mem _ hx))
  rw [h.sum_eq,List.sum_cons] at hz
  rw [h.length_eq,List.length_cons] at hr
  have h0 (u : ℝ) (hv : u ≤ 0) : quintic u = 0 := by norm_num [quintic,max_eq_left hv]
  have h1 := Wave.diff_of_nonpos quintic h0 hu (by linarith : 1/2-α ≤ 0)
  have h2 := Wave.diff_of_nonpos quintic h0 hu (by linarith : r.sum-1/2 ≤ 0)
  have h3 := annihilation (l:=r) (by omega) (1/2)
  rw [reflect5,h2,mul_zero,sub_zero] at h3
  rw [Wave.diff_perm _ h,Wave.diff,h3,h1,sub_zero]

theorem strip (hm : 1 < m) (hr : 7 ≤ m.primeFactors.card)
    (hq : q ∈ m.primeFactors) (he : m ≤ q^2) : pulse5 m = 0 := by
  have h : Wave.len m q ∈ Wave.lengths m m := by
    apply List.mem_map_of_mem
    rwa [List.mem_dedup,← List.mem_toFinset,Nat.toFinset_factors]
  have hx : 1/2 ≤ Wave.len m q := by
    have hl : 0 < log m := log_pos (by exact_mod_cast hm)
    have hv := log_le_log (by positivity : 0 < (m:ℝ)) (Nat.cast_le.mpr he)
    rw [Nat.cast_pow,log_pow] at hv
    rw [Wave.len,le_div_iff₀ hl]
    norm_num at hv
    linarith
  rw [via_wave (by omega : m ≠ 0),large_diff Wave.lengths_nonneg
      (by rwa [Rise.length_eq]) (wave_le hm) h hx,mul_zero]

#print axioms wave_le
#print axioms large_diff
#print axioms strip

end ZwsAudit.Quint
end
