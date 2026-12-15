import ZwsCheckPrimeMarkLoad

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def massAt (z X : ℕ) := ∑ q ∈ words z X, Zero.coeff q

lemma mass_nn (z X : ℕ) : 0 ≤ massAt z X := sum_nonneg fun _ _ => Zero.coeff_nonneg _

lemma mass_one (z : ℕ) (hx : 1 ≤ X) : 1 ≤ massAt z X := by
  simpa only [Zero.coeff1,massAt] using single_le_sum
    (f:=Zero.coeff) (fun q _ => Zero.coeff_nonneg q) (words_one z hx)

lemma load_primes (z X : ℕ) : loadWeight (Cap.primesTo z) X = massAt z X := by
  refine sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [loadSet,words,Cap.primesTo,mem_filter,mem_Icc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h r hr hv
    exact lt_of_not_ge fun he => h r ⟨⟨hr.two_le,he⟩,hr⟩ hv
  rintro h r ⟨⟨_,he⟩,hr⟩ hv
  exact he.not_gt (h r hr hv)

def density (z : ℕ) := ∏ p ∈ Cap.primesTo z, (1 - 1/(p:ℝ))
lemma correlation (z X : ℕ) : density z * levelSum X ≤ massAt z X := by
  have hp : ∀ r ∈ Cap.primesTo z, Nat.Prime r := fun _ h => (mem_filter.mp h).2
  have hn : 0 ≤ density z := prod_nonneg fun p h =>
    sub_nonneg.mpr ((div_le_one (by exact_mod_cast (hp p h).pos : 0 < (p:ℝ))).mpr
      (by exact_mod_cast (hp p h).one_lt.le))
  have hi : density z * ∏ r ∈ Cap.primesTo z, (1+Zero.coeff r) = 1 := by
    rw [density,← prod_mul_distrib]
    refine prod_eq_one fun r hr => ?_
    rw [Zero.coeffp (hp r hr)]
    have h : (1:ℝ) < r := by exact_mod_cast (hp r hr).one_lt
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (level_load hp X) hn).trans_eq ?_
  rw [← mul_assoc,hi,one_mul,load_primes]

theorem density_floor :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop, C ≤ density z * log z := by
  obtain ⟨_,γ,K,hK,_,h⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  let C := exp (-γ) / 2
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop 3,logNatTop.eventually (eventually_ge_atTop (K/C))]
    with z hz hh
  have hh' : |density z - exp (-γ) / log z| ≤ K / log z ^ 2 := by
    simpa only [density,Cap.primesTo,Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.filter_eq]
      using (h z hz).2.2
  have hl := Real.log_pos (show (1:ℝ) < z by exact_mod_cast (by omega : 1 < z))
  have he := (abs_le.mp hh').1
  field_simp at he
  apply le_of_mul_le_mul_right _ hl
  have hk := (div_le_iff₀ hc).mp hh
  unfold C at *
  linarith only [he,hk]

theorem height_floor : ∀ᶠ X : ℕ in atTop, log X ≤ 2 * levelSum X := by
  filter_upwards [eventually_ge_atTop 1,logNatTop.eventually (eventually_ge_atTop (20 * Strip.reserve))]
    with X hx hl
  have he := (abs_le.mp (translate hx hx)).2
  rw [Nat.div_self hx,div_self (by positivity : (X:ℝ) ≠ 0),Real.one_rpow] at he
  linarith only [he,hl,level_nn 1]

theorem broad :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : ℕ in atTop, ∀ X : ℕ, z ≤ X →
      log X ≤ C * log z * massAt z X := by
  obtain ⟨C,hc,h⟩ := density_floor
  refine ⟨2/C,by positivity,?_⟩
  obtain ⟨t,hh⟩ := eventually_atTop.mp height_floor
  filter_upwards [h,eventually_ge_atTop t] with z hz hz1 X hx1
  have hx := hh X (hz1.trans hx1)
  have hl := log_nn z
  have he := mul_le_mul_of_nonneg_right (correlation z X) hl
  have ht := mul_le_mul_of_nonneg_right hz (level_nn X)
  have hs := mul_le_mul_of_nonneg_left hx hc.le
  field_simp
  linarith only [hs,he,ht]

#print axioms mass_nn
#print axioms mass_one
#print axioms load_primes
#print axioms correlation
#print axioms density_floor
#print axioms height_floor
#print axioms broad

end ZwsAudit.PrimeMark
end
