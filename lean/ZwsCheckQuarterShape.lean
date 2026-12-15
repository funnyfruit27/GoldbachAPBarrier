import ZwsCheckQuarterPressure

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

def room (n m : ℕ) := 2*right < coordinate n m ∧ coordinate n m ≤ 1 ∧ 0 < m
def Four (n r m : ℕ) (α β : ℝ) : Prop :=
  ∃ q t u : ℕ, q.Prime ∧ t.Prime ∧ q ≠ t ∧ u.Prime ∧
    coordinate n q < β ∧ coordinate n t < β ∧
    coordinate n r < coordinate n u ∧
    m = r*q*t*u ∧ lights n m β = {q,t} ∧ α < coordinate n q + coordinate n t

lemma wide :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ samples (n/2) (5*n/8), room n (n-p) := by
  filter_upwards [Cap.powers_enough (by norm_num [right] : 0 < 1-2*right) 4,
    logNatTop.eventually (eventually_gt_atTop 0),eventually_ge_atTop 8] with n ht hl hn p hp
  have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hm : 1 ≤ n-p := by omega
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have h1 := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n:ℝ)^(2*right))
  rw [← Real.rpow_add hn0,sub_add_cancel,Real.rpow_one] at h1
  have h2 : (n:ℝ) < 4*((n-p:ℕ):ℝ) := by exact_mod_cast (show n < 4*(n-p) by omega)
  refine ⟨lt_of_not_ge fun h => ?_,(coordinate_le hl hm).mpr ?_,hm⟩
  · linarith only [h1,h2,(coordinate_le hl hm).mp h]
  rw [Real.rpow_one]
  exact_mod_cast Nat.sub_le n p

lemma disjoint_sizes (hl : 0 < log n) (hr : r ∈ line n) (hb : coordinate n r + β ≤ right) :
    β < 1/4 ∧ β < coordinate n r := by
  unfold right at hb
  constructor <;> linarith only [hb,(x_line hl hr).2.1]

lemma tetra (hl : 0 < log n) (hr : r ∈ line n)
    (hb : coordinate n r + β ≤ right) (hm : room n m) (hd : r ∣ m)
    (ha : bad n m α β) :
    ∃ q t u : ℕ, q.Prime ∧ t.Prime ∧ q ≠ t ∧ 0 < u ∧
      coordinate n q < β ∧ coordinate n t < β ∧
      coordinate n r < coordinate n u ∧ m = r*q*t*u := by
  obtain ⟨q,hq,t,ht,he⟩ := one_lt_card.mp ha.1
  obtain ⟨hp,hqd,_,hq1⟩ := light_iff.mp hq
  obtain ⟨hp',htd,_,ht1⟩ := light_iff.mp ht
  have h := disjoint_sizes hl hr hb
  have hr1 := (x_line hl hr).1
  have hq2 : r ≠ q := by rintro rfl;linarith only [hq1,h.2]
  have ht2 : r ≠ t := by rintro rfl;linarith only [ht1,h.2]
  have hu := ((Nat.coprime_primes hr1 hp).mpr hq2).mul_dvd_of_dvd_of_dvd hd hqd
  have hv : (r*q).Coprime t := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hr1 hp').mpr ht2,(Nat.coprime_primes hp hp').mpr he⟩
  obtain ⟨u,hu⟩ := hv.mul_dvd_of_dvd_of_dvd hu htd
  have h0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hm.2.2 : 0 < r*q*t*u)
  refine ⟨q,t,u,hp,hp',he,h0,hq1,ht1,?_,hu⟩
  have hh := hm.1
  rw [hu,coord_mul n (Nat.mul_pos (Nat.mul_pos hr1.pos hp.pos) hp'.pos) h0,
    coord_mul n (Nat.mul_pos hr1.pos hp.pos) hp'.pos,coord_mul n hr1.pos hp.pos] at hh
  linarith only [hh,hb,hq1,ht1]

#print axioms wide
#print axioms tetra

end ZwsAudit.Quarter
end
