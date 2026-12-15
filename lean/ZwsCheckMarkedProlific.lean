import ZwsCheckMarkedCost

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem check_suspect (hn : 4096 ≤ n) (h : p ∈ suspects n) :
    1 < p ∧ 1 < n-p ∧ p < n ∧ ¬p.Prime ∧ ¬(n-p).Prime ∧
    beyond (rangeLimit n 3) p ∧ beyond (rangeLimit n 3) (n-p) ∧
    profile (standard n) p < 0 ∧ ∃ r : ℕ, r.Prime ∧ rangeLimit n 3 < r ∧ r ≤ 8 * standard n ∧ r ∣ p := by
  obtain ⟨ha,hv⟩ := mem_filter.mp h
  obtain ⟨hb,hc,hd⟩ := mem_filter.mp ha
  obtain ⟨he,hf,hg⟩ := mem_filter.mp hb
  obtain ⟨hw,ht⟩ := mem_Ioc.mp he
  unfold Coupled.start at hw
  unfold Coupled.stop at ht
  have hu := beyond_wheel hc
  obtain ⟨r,hr,hx,hy⟩ := Rougher.prime_divisor (standard_scale hn).lower hv
  exact ⟨by omega,by omega,by omega,hf,hg,hu,beyond_wheel hd,hv,r,hr,hu r hr hy,hx,hy⟩

theorem many_both (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
    n * sigma n / 8 ≤ (suspects n).card * log n ^ (2+ε:ℝ) := by
  filter_upwards [necessary g,priced 3 he,eventually_ge_atTop 4096] with n hh hv hn ev hm
  refine (hh ev hm).trans ?_
  rw [← sum_neg_distrib,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => (neg_le_abs _).trans ?_
  obtain ⟨ha,_,hb,_,_,hz,_⟩ := check_suspect hn hp
  exact hv _ (by omega) hb.le hz

lemma rough_min (hp : 1 < p) (hb : beyond z p) : z < p.minFac :=
  hb _ (Nat.minFac_prime hp.ne') (Nat.minFac_dvd p)

#print axioms check_suspect
#print axioms many_both

end ZwsAudit.Marked
end
