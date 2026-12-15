import ZwsCheckScreenedPrime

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

def Smooth (n d : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ d → coordinate n q ≤ 17/100
def smoothSet (n : ℕ) (z : ℝ) := (Hinge.cutoff n z).filter (Smooth n)
def mean (n : ℕ) (z : ℝ) :=
  ∑ d ∈ smoothSet n z, Hinge.coeff n z d * localMass n d

lemma coord_mul (n : ℕ) (hp : 0 < p) (hq : 0 < q) :
    coordinate n (p*q) = coordinate n p + coordinate n q := by
  rw [coordinate,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]
  rfl

lemma coord_mono (hl : 0 < log n) (hp : 0 < p) (hpq : p ≤ q) :
    coordinate n p ≤ coordinate n q :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hpq)) hl.le

lemma smooth_one (n : ℕ) : Smooth n 1 :=
  fun _ hq hd => (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim

lemma smooth_of_dvd (hd : Smooth n d) (he : e ∣ d) : Smooth n e :=
  fun q hq h => hd q hq (h.trans he)

lemma smooth_coprime (hl : 0 < log n) (hr : r ∈ ambient n) (hd : Smooth n d) :
    r.Coprime d := by
  obtain ⟨hp,he,_⟩ := ambient_spec hl hr
  exact hp.coprime_iff_not_dvd.mpr fun h => he.not_ge (hd r hp h)

lemma not_smooth_base (hl : 0 < log n) (hz : Z ≤ 33/100)
    (hd : d ∈ Hinge.cutoff n Z) (hc : n.Coprime d) (hs : ¬Smooth n d) :
    ∃ r ∈ ambient n, r ∣ d := by
  unfold Smooth at hs
  push Not at hs
  obtain ⟨r,hp,hr,hx⟩ := hs
  have hd1 := (mem_Icc.mp hd).1
  have hy := (coord_mono hl hp.pos (Nat.le_of_dvd hd1 hr)).trans
    (((in_range hl hd1).mp hd).trans hz)
  exact ⟨r,Cap.in_factors.mpr ⟨hp,not_le.mp (mt (coordinate_le hl hp.pos).mpr hx.not_ge),
    (coordinate_le hl hp.pos).mp (by linarith only [hy]),hc.of_dvd_right hr⟩,hr⟩

lemma smaller (hl : 0 < log n) (hz : Z ≤ 33/100) (hd : d ∈ Hinge.cutoff n Z)
    (hr : r ∈ ambient n) (hs : s ∈ ambient n) (h : r*s ∣ d) : False := by
  have hd1 := (mem_Icc.mp hd).1
  obtain ⟨hp,hx,_⟩ := ambient_spec hl hr
  obtain ⟨hq,hy,_⟩ := ambient_spec hl hs
  have hw := (coord_mono hl (mul_pos hp.pos hq.pos) (Nat.le_of_dvd hd1 h)).trans
    ((in_range hl hd1).mp hd)
  rw [coord_mul n hp.pos hq.pos] at hw
  linarith only [hw,hx,hy,hz]

lemma unique_large (hl : 0 < log n) (hz : Z ≤ 33/100) (hd : d ∈ Hinge.cutoff n Z)
    (hr : r ∈ ambient n) (hs : s ∈ ambient n) (hd1 : r ∣ d) (hd2 : s ∣ d) :
    r = s := by
  by_contra h
  have hc := (Nat.coprime_primes (ambient_spec hl hr).1 (ambient_spec hl hs).1).mpr h
  exact smaller hl hz hd hr hs (hc.mul_dvd_of_dvd_of_dvd hd1 hd2)

lemma split_indicator (hl : 0 < log n) (hz : Z ≤ 33/100)
    (hd : d ∈ Hinge.cutoff n Z) (t : ℝ) :
    (if Smooth n d then t*localMass n d else 0) =
      t*localMass n d - ∑ r ∈ ambient n, if r ∣ d then t*localMass n d else 0 := by
  by_cases hc : n.Coprime d
  swap
  · simp [localMass,hc]
  by_cases hs : Smooth n d
  · have he := fun (r : ℕ) (hr : r ∈ ambient n) => (ambient_spec hl hr).1.coprime_iff_not_dvd.mp (smooth_coprime hl hr hs)
    rw [sum_eq_zero (fun r hr => ite_eq_right (he r hr)),ite_eq_left hs,sub_zero]
  obtain ⟨r,hr,h⟩ := not_smooth_base hl hz hd hc hs
  rw [sum_eq_single_of_mem r hr,ite_eq_left h,ite_eq_right hs,sub_self]
  exact fun s hs' he => ite_eq_right fun hs'' => he (unique_large hl hz hd hs' hr hs'' h)

#print axioms smooth_coprime
#print axioms not_smooth_base
#print axioms smaller
#print axioms unique_large
#print axioms split_indicator

end ZwsAudit.Screened
end
