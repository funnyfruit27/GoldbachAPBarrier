import ZwsCheckTwinsSieve

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def raise (h : ℕ) := ∏ p ∈ oddDiv h, (1 + 1 / ((p:ℝ)-2))

lemma odd_half (hh : 1 ≤ h) : oddDiv (2*h) = oddDiv h := by
  ext p
  simp only [oddDiv,mem_filter,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp,hd,_⟩,ht⟩
    have hu : ¬p ∣ 2 := fun hx => ht.not_ge (Nat.le_of_dvd (by decide) hx)
    exact ⟨⟨hp,(hp.dvd_mul.mp hd).resolve_left hu,by omega⟩,ht⟩
  rintro ⟨⟨hp,hd,_⟩,ht⟩
  exact ⟨⟨hp,dvd_mul_of_dvd_right hd _,by omega⟩,ht⟩

lemma raising (hh : 1 ≤ h) : raise h ≤ sigma (2*h) := by
  have hu : oddDiv 2 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    exact (mem_filter.mp hp).2.not_ge (Nat.le_of_dvd (by decide)
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1))
  have hb : 1 ≤ 2 * ∏' p : ℕ, twin p := by
    have hx := sigma_ge (n:=2) le_rfl (by decide)
    rw [sigma,← oddDiv,hu,prod_empty,mul_one] at hx
    exact hx
  have he (p : ℕ) (hp : p ∈ oddDiv h) : 0 < (p:ℝ)-2 :=
    sub_pos.mpr (by exact_mod_cast (mem_filter.mp hp).2)
  have hr : 0 ≤ raise h := by
    refine prod_nonneg fun p hp => ?_
    have := he p hp
    positivity
  have hx : (∏ p ∈ oddDiv h, (((p:ℝ)-1)/((p:ℝ)-2))) = raise h := by
    refine prod_congr rfl fun p hp => ?_
    have := he p hp
    field_simp
    ring
  rw [sigma,← oddDiv,odd_half hh,hx]
  exact le_mul_of_one_le_left hr hb

lemma height (hh : 1 ≤ h) (hz : 4 ≤ z) :
    log z ^ 2 ≤ 16 * selbergG (goldbachSieve h z) z * sigma (2*h) := by
  have hz' : (4:ℝ) ≤ z := by exact_mod_cast hz
  have hz1 : (1:ℝ) ≤ z := by linarith
  have hz0 : 0 < (z:ℝ) := by positivity
  have hv := selbergG_twin_le_goldbach_mul_singular h (by omega) hz1
  have ht := (selbergG_twinSieve_ge_sq_log hz').trans hv
  have hp := ht.trans (mul_le_mul_of_nonneg_left (raising hh) (selbergG_pos hz1).le)
  have hq : log z / 2 ≤ log ((⌊√(z:ℝ)⌋₊ + 1 : ℕ):ℝ) := by
    rw [← log_sqrt hz0.le]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hr := pow_le_pow_left₀ (by have := log_nn z;positivity) hq 2
  linarith only [hp,hr]

#print axioms odd_half
#print axioms raising
#print axioms height

end ZwsAudit.Twins
end
