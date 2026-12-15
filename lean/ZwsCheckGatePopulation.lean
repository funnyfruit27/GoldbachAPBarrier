import ZwsCheckGateJoint

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Slice ZwsAudit.Zero ZwsAudit.Balance
open PrimeSimplex MeasureTheory
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/-- No primality condition on the reflection. Index d means d+1 distinct
prime factors. Retain only the integer window strictly to the right of 3N/8. -/
def population (n d : ℕ) := Slice.layer (n/2) (1/6) d

lemma in_population (hn : 16 ≤ n) (ev : Even n) (h : m ∈ group n (d+1)) :
    m ∈ population n d := by
  obtain ⟨hF,hs,hr⟩ := mem_filter.mp h
  obtain ⟨h1,h2,h3,_,hp,_⟩ := pool_info hF
  obtain ⟨x,rfl⟩ := even_iff_two_dvd.mp ev
  have hin : 3*x/4+1 ≤ m := by
    by_contra! hh
    have h5 : 5 ∣ 2*x-m := ⟨x/4,by omega⟩
    rcases (Nat.dvd_prime hp).mp h5 with h0 | h0 <;> omega
  rw [population,show 2*x/2=x by omega]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hin,by omega⟩,by omega,h2,hs,
    fun p hp' => (factor_floor hF hp').2.le⟩,hr⟩

lemma population_floor (hn : 16 ≤ n) (ev : Even n) (d : ℕ) :
    observed n (d+1) ≤ amount n (population n d) := by
  refine mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => in_population hn ev h)
    (fun _ _ _ => Positive.theta_nn _)

/-- Arithmetic reference mass, without reflected primality and without integrals. -/
def reference (n d : ℕ) :=
  log n * ∑ _ ∈ population n d, sigma n

def excess (n d : ℕ) :=
  log n * ∑ m ∈ population n d, (theta (n-m) - sigma n)

lemma excess_identity (n d : ℕ) :
    excess n d = amount n (population n d) - reference n d := by
  rw [excess,sum_sub_distrib,mul_sub]
  rfl

theorem population_cap (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → reference n d ≤ (rate d + ε)*bench n := by
  have h := plain_cost (F:=fun _ : Fin d → ℝ => (1:ℝ))
    (by norm_num : (0:ℝ) < 1/6) continuous_const (fun _ => zero_le_one) he
  obtain ⟨X,hX⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (2*X),eventually_ge_atTop 2] with n hn h2 ev
  have hz := zero_le_one.trans (Zero.sigma_ge h2 ev)
  obtain ⟨x,rfl⟩ := even_iff_two_dvd.mp ev
  have hp := hX x (by omega) (fun _ => 1) (fun _ _ _ => le_rfl)
  have he' := mul_le_mul_of_nonneg_right hp hz
  rw [reference,population,show 2*x/2=x by omega]
  unfold rate bench
  unfold Slice.span at he'
  simp only [sum_const,nsmul_eq_mul,mul_one] at he' ⊢
  rwa [← mul_assoc,← mul_assoc (weightedMass _ _ + ε)]

#print axioms in_population
#print axioms population_floor
#print axioms excess_identity
#print axioms population_cap

end ZwsAudit.Gate
end
