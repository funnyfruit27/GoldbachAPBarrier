import ZwsCheckCubeDiscount

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory
open ZwsAudit.Shell
open ZwsAudit.Screened hiding price
open ZwsAudit.Quarter (lights product bad Four light_primes product_dvd product_pos includes product_four four_cases coprime_here ticket)
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma outside_bound (hl : 0 < log n) (hr : r ∈ line n) (hp : p ∈ samples (n/2) (5*n/8))
    (hm : room n (n-p)) (hv : relevant n r (n-p)) (hf : (n-p).primeFactorsList.length = 4)
    (hx : Outside n (n-p)) :
    log n * logWeight p * (-psi n (endA n r) (endB n r) (n-p)) ≤ charge n p ∧
    ∀ s ∈ line n, s ∣ n-p → s=r := by
  obtain ⟨_,_,hb⟩ := ramp_bounds hl hr
  obtain ⟨_,q,t,u,hq,ht,hne,hu,hq1,ht1,hu1,he,hs,hqt⟩ :=
    (alternatives hl hr hb hm hv.1 hv.2).resolve_left (by omega)
  obtain ⟨v,hp',hd,hv1,hv2⟩ := hx
  obtain ⟨hr1,_,hr2,_⟩ := x_line hl hr
  have hb1 := (disjoint_sizes hl hr hb).1
  have hx0 : (1/4:ℝ) < Shell.edge := by norm_num [Shell.edge,gap]
  have hq2 := hq1.trans hb1
  have ht2 := ht1.trans hb1
  have hvu : v = u := by
    rcases four_cases hp' hr1 hq ht hu he hd with h|h|h|h
    · subst v;exact (hv1.not_ge hr2).elim
    · subst v;linarith only [hv1,hx0,hq2]
    · subst v;linarith only [hv1,hx0,ht2]
    exact h
  subst v
  have hu2 : u ∈ strip n := Cap.in_factors.mpr ⟨hu,
    lt_of_not_ge fun hh => hv1.not_ge ((coordinate_le hl hu.pos).mpr hh),
    (coordinate_le hl hu.pos).mp hv2.le,coprime_here hp hm.2.2 hu hd⟩
  constructor
  · by_cases h : gap < coordinate n t
    · exact is_charged hl hr hm hp hq ht hne hu2 h hq2 ht2 he hs
    have h' : gap < coordinate n q := by
      unfold endA lowerEnd at hqt
      unfold Shell.edge at hr2
      linarith only [hqt,hr2,h,Shell.gap_pos]
    have he' : n-p = r*t*q*u := by rw [he];ring
    rw [Finset.pair_comm] at hs
    exact is_charged hl hr hm hp ht hq hne.symm hu2 h' ht2 hq2 he' hs
  intro s hs' hsd
  obtain ⟨hs0,hs1,hs2,_⟩ := x_line hl hs'
  rcases four_cases hs0 hr1 hq ht hu he hsd with h|h|h|h
  · exact h
  · subst s;exact (hq2.not_ge hs1.le).elim
  · subst s;exact (ht2.not_ge hs1.le).elim
  subst s;exact (hv1.not_ge hs2).elim

lemma outside_cost (hl : 0 < log n) (hp : p ∈ samples (n/2) (5*n/8))
    (hm : room n (n-p)) (hf : (n-p).primeFactorsList.length ≤ 4) :
    log n * logWeight p * (∑ r ∈ line n, outstanding n r (n-p)) ≤ charge n p := by
  by_cases h : ∃ r ∈ line n, relevant n r (n-p) ∧ DebtTail n (n-p)
  · obtain ⟨r,hr,hv,hd⟩ := h
    obtain ⟨h4,hx⟩ := hd.resolve_left (by omega)
    obtain ⟨h1,h2⟩ := outside_bound hl hr hp hm hv h4 hx
    rw [sum_eq_single_of_mem r hr,outstanding,ite_eq_left (And.intro hv hd)]
    · exact h1
    intro s hs hne
    exact ite_eq_right fun he => hne (h2 s hs he.1.1)
  have h0 : (∑ r ∈ line n, outstanding n r (n-p)) = 0 :=
    sum_eq_zero fun r hr => ite_eq_right fun he => h ⟨r,hr,he⟩
  rw [h0,mul_zero]
  exact charge_nn n p

#print axioms outside_bound
#print axioms outside_cost


def value (n p : ℕ) := log n * logWeight p * (∑ r ∈ line n, response n r (n-p))
def five (n p : ℕ) := if 5 ≤ (n-p).primeFactorsList.length then -value n p else 0
def extra (n p : ℕ) :=
  if 5 ≤ (n-p).primeFactorsList.length then 0 else max 0 (value n p - Shell.stock n p)
def net (n : ℕ) := ∑ p ∈ samples (n/2) (5*n/8), five n p
def bonus (n : ℕ) := ∑ p ∈ samples (n/2) (5*n/8), extra n p

lemma bonus_nn (n : ℕ) : 0 ≤ bonus n := by
  apply sum_nonneg
  intro p _
  unfold extra
  split
  · exact le_rfl
  exact le_max_left _ _

lemma account (hl : 0 < log n) (hp : p ∈ samples (n/2) (5*n/8))
    (hm : room n (n-p)) :
    Shell.stock n p + extra n p ≤ value n p + five n p + charge n p := by
  by_cases hf : 5 ≤ (n-p).primeFactorsList.length
  · rw [extra,five,ite_eq_left hf,ite_eq_left hf,no_stock hf]
    linarith only [charge_nn n p]
  have h1 := outside_cost hl hp hm (by omega)
  have h2 := together hl hp hm
  rw [sum_add_distrib] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hl.le (show 0 ≤ logWeight p from
    Real.log_natCast_nonneg p))
  have h4 : Shell.stock n p ≤ value n p + charge n p := by
    unfold Shell.stock value
    linarith only [h1,h3]
  rw [extra,five,ite_eq_right hf,ite_eq_right hf,add_zero,add_max]
  exact max_le (by simpa only [add_zero] using h4) (by linarith only [charge_nn n p])

#print axioms bonus_nn
#print axioms account

end ZwsAudit.Cube
end
