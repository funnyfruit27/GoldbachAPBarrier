import ZwsCheckPrimeMarkGuardCompare

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {P : Finset ℕ} {f : ℕ → ℝ}

lemma forcedProd_dvd (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (t : ℕ) :
    forcedProd t P ∣ t.factorial := by
  rw [forcedProd,← prod_filter]
  exact (mod_dvd (fun p hp => hP p (mem_filter.mp hp).1)).mpr fun p hp =>
    (hP p (mem_filter.mp hp).1).dvd_factorial.mpr (mem_filter.mp hp).2

lemma guardPrice_total (hP : P ⊆ Nat.primesLE X) (ht : 1 ≤ t) (hu : t ≤ X) :
    ∑ p ∈ P, guardPrice t p ≤ (t:ℝ)⁻¹ := by
  let f (p : ℕ) := -(↑(p-1):ℝ)⁻¹
  have he : ∑ p ∈ P, guardPrice t p =
      ∑ p ∈ P.filter (fun p => t < p), (f (p+1)-f p) := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold guardPrice f
    rw [Nat.add_sub_cancel]
    split_ifs <;> first | ring1 | omega
  rw [he]
  have hs : P.filter (fun p => t < p) ⊆ Ico (t+1) (X+1) := by
    intro p hp
    have h := mem_filter.mp hp
    have := (Nat.mem_primesLE.mp (hP h.1)).1
    rw [mem_Ico]
    omega
  apply (sum_le_sum_of_subset_of_nonneg hs ?_).trans
  · rw [sum_Ico_sub f (by omega)]
    simp only [f,Nat.add_sub_cancel,sub_neg_eq_add]
    linarith only [show 0 ≤ (X:ℝ)⁻¹ by positivity]
  intro p hp _
  have h := mem_Ico.mp hp
  unfold f
  rw [Nat.add_sub_cancel,sub_nonneg,neg_le_neg_iff,←one_div,←one_div]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le p 1)

def basicHit (p : ℕ) := (p:ℝ)⁻¹

lemma basic_sane (hp : ∀ p ∈ P, p.Prime) : saneHit P basicHit := by
  intro p h
  have hh := (hp p h).one_lt
  unfold basicHit
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast hh.le)⟩

lemma local_sane (ev : Even n) (hp : ∀ p ∈ P, p.Prime) : saneHit P (localMass n) := by
  intro p h
  have hv := Sieve.mass_bounds ev (hp p h)
  exact ⟨hv.1,hv.2.1.trans (by norm_num)⟩

lemma hitCDF_actual (ev : Even n) (ht : 1 ≤ t) (hu : t ≤ X) (hR : t.factorial*R ≤ z) :
    hitCDF (Nat.primesLE X) basicHit R 1 ≤
      hitCDF (Nat.primesLE X) (localMass n) z 1 + (t:ℝ)⁻¹ := by
  let P := Nat.primesLE X
  have hp (p) (h : p ∈ P) := (Nat.mem_primesLE.mp h).2
  have hc (p) (h : p ∈ P) (hv : t<p) :
      localMass n p ≤ basicHit p + guardPrice t p := by
    rw [Sieve.mass_prime n (hp p h),basicHit,guardPrice,ite_eq_right (not_le.mpr hv),
      Nat.cast_sub (hp p h).one_lt.le,Nat.cast_one,add_sub_cancel]
    split
    · have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
      positivity
    exact le_rfl
  have hb := hitCDF_compare hp (local_sane ev hp) (basic_sane hp) hc z 1
  refine le_trans ?_ (hb.trans (add_le_add le_rfl (guardPrice_total (Subset.refl _) ht hu)))
  have hw := Nat.le_of_dvd (Nat.factorial_pos t) (forcedProd_dvd P hp t)
  refine sum_le_sum fun D _ => ?_
  simp only [one_mul]
  split
  next h =>
    rw [ite_eq_left ((Nat.mul_le_mul hw h).trans hR)]
  split <;> first | exact law_nonneg (basic_sane hp) D | exact le_rfl

#print axioms forcedProd_dvd
#print axioms guardPrice_total
#print axioms basic_sane
#print axioms local_sane
#print axioms hitCDF_actual

end ZwsAudit.PrimeMark
end
