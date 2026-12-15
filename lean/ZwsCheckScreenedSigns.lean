import ZwsCheckScreenedSupport
import ZwsCheckScreenedObserve
import ZwsCheckScreenedSupply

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

def Risk (n r m : ℕ) : Prop :=
  r ∈ largePrimes n m ∧ 2 ≤ (smalls n m).card ∧
  left < coordinate n r + coordinate n (root n m) ∧
  (largePrimes n m).card ≤ 3 ∧
  (∑ q ∈ (largePrimes n m).erase r, coordinate n q) < 1-left

lemma no_small (hl : 0 < log n) (hr : r ∈ ambient n) (hh : smalls n m = ∅) :
    weight n r m = 1 := by
  have he : root n m = 1 := by simp [root,hh,modulus]
  simp [weight,he,unit hl hr]

lemma one_small (hl : 0 < log n) (hr : r ∈ ambient n) (hh : (smalls n m).card = 1) :
    0 ≤ weight n r m := by
  obtain ⟨p,hp⟩ := card_eq_one.mp hh
  have hq : p.Prime := small_prime n m p (hp ▸ mem_singleton_self _)
  have he : root n m = p := by simp [root,hp,modulus]
  rw [weight,he,hq.divisors,sum_pair (Ne.symm hq.ne_one),Zero.mob1,Zero.mobp hq,unit hl hr]
  linarith only [(factor_range n r p).2]

lemma root_large (h : (smalls n m).Nonempty) : 1 < root n m := by
  obtain ⟨p,hp⟩ := h
  have h1 := small_prime n m p hp
  have hd : p ∣ root n m := dvd_prod_of_mem (fun q => q) hp
  exact h1.one_lt.trans_le (Nat.le_of_dvd (root_pos n m) hd)

theorem risk_if_neg (hl : 0 < log n) (hm : 0 < m) (hm' : m ≤ n)
    (hr : r ∈ ambient n) (h : signals n r m < 0) : Risk n r m := by
  rw [signals] at h
  split at h
  swap
  · exact (lt_irrefl _ h).elim
  rename_i hd
  obtain ⟨hp,hs,_⟩ := ambient_spec hl hr
  have h1 := large_spec.mpr ⟨hp,hd,hm.ne',hs⟩
  have he : (smalls n m).Nonempty := by
    by_contra! hh
    rw [no_small hl hr hh] at h
    norm_num at h
  have h2 : 2 ≤ (smalls n m).card := by
    have h3 := card_pos.mpr he
    by_contra! hc
    exact h.not_ge (one_small hl hr (by omega))
  have h3 : left < coordinate n r + coordinate n (root n m) := by
    by_contra! hc
    exact h.not_ge (zero_at_root hl (root_large he) hc).ge
  exact ⟨h1,h2,h3,short_others hl hm hm' h1 h3⟩

lemma has_none (hl : 0 < log n) (hr : r ∈ ambient n) (hm : m.minFac = r) :
    smalls n m = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨hp,he,_,h⟩ := small_spec.mp hq
  have h1 : r ≤ q := hm ▸ Nat.minFac_le_of_dvd hp.two_le he
  exact (ambient_spec hl hr).2.1.not_ge
    ((coord_mono hl (ambient_spec hl hr).1.pos h1).trans h)

lemma earned (hl : 0 < log n) (hr : r ∈ ambient n) (hp : p ∈ locations n r) :
    signals n r (n-p) = 1 ∧ ¬ Risk n r (n-p) := by
  have he := (mem_filter.mp (place_info hp).2).2
  have h := has_none hl hr he
  rw [signals,ite_eq_left (show r ∣ n-p from he ▸ Nat.minFac_dvd (n-p)),no_small hl hr h]
  exact ⟨rfl,fun hx => by simpa [h] using hx.2.1⟩

#print axioms one_small
#print axioms risk_if_neg
#print axioms has_none
#print axioms earned

end ZwsAudit.Screened
end
