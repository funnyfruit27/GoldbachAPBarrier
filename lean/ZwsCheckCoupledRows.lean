import ZwsCheckCoupledFrame

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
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
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem leftover (hw : Frame n a b) (hp : p ∈ samples a b) : 0 < n-p := by
  have := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have := hw.upper
  have := hw.large
  omega

theorem left_count (hw : Frame n a b) (d : ℕ) :
    (((samples a b).filter (fun p => d ∣ n-p)).card:ℝ) ≤ (n:ℝ) / d := by
  have hs : ((samples a b).filter (fun p => d ∣ n-p)).card ≤
      ((range n).filter (fun p => d ∣ p+1)).card := by
    refine card_le_card_of_injOn (fun p => n-p-1) ?_ ?_
    · intro p hp
      obtain ⟨he,hc⟩ := mem_filter.mp hp
      have := leftover hw he
      change n-p-1 ∈ (range n).filter (fun p => d ∣ p+1)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel this]⟩
    · intro p hp q hq he
      have h1 := leftover hw (mem_filter.mp hp).1
      have h2 := leftover hw (mem_filter.mp hq).1
      change n-p-1 = n-q-1 at he
      omega
  rw [Nat.card_multiples] at hs
  refine (Nat.cast_le.mpr hs).trans ?_
  by_cases hd : d = 0
  · simp [hd]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < d)]
  exact_mod_cast Nat.div_mul_le_self n d

lemma weighted_count (hw : Frame n a b) (d : ℕ) :
    |AP n (samples a b) logWeight d| ≤ n / (d:ℝ) * log n := by
  have hl : 0 ≤ log n := by linarith [hw.high]
  rw [AP]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => log n) (fun p hp => ?_)).trans ?_
  · obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    rw [logWeight,abs_of_nonneg (log_nn p)]
    exact log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast h2.trans hw.ab.2.2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (left_count hw d) hl

lemma coarse_bound (hw : Frame n a b) (hc : Cheap n C) (h1 : 1 ≤ d) (h2 : d ≤ n) :
    |billRow n a b d| ≤ (1+C) * ((n:ℝ)/d) * log n := by
  obtain ⟨hm,hd⟩ := mass_bound hc h1 h2
  have ha : 0 ≤ expected a b := sub_nonneg.mpr (by exact_mod_cast hw.sorted)
  have hb : expected a b ≤ (n:ℝ) := by
    rw [expected]
    exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast hw.ab.2.2)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg ha hm)]
  refine (add_le_add (weighted_count hw d) (mul_le_mul hb hd hm (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem primes (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a b, Frame n a b → Rows n a b C := by
  obtain ⟨K,hK,hr⟩ := aprime g
  obtain ⟨D,hD,hd⟩ := cheap
  have hd' : 0 < D := by linarith
  refine ⟨√(K * (1+D)),by positivity,?_⟩
  filter_upwards [hd] with n h a b hw d h1 h2 j ha hb
  have hw' : Frame n a j := ⟨hw.large,hw.high,hw.lower,ha,hb.trans hw.upper⟩
  exact geometric (by linarith [hw.high]) hd'.le hK.le (hr hw j ha hb d h1 h2)
    (coarse_bound hw' h h1 (h2.trans (hw.sorted.trans hw.ab.2.2)))

#print axioms left_count
#print axioms primes

end ZwsAudit.Coupled
end
