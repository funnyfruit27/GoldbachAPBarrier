import ZwsCheckPrimeMarkVeilMain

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

lemma sieve_prime_exact (hn : 1 ≤ n) (ha : 1/2 ≤ α) (hp : powerAt n α < p) (h : p ≤ n) :
    IsUnit (p : ZMod (lawMod n α)) ↔ p.Prime := by
  rw [ZMod.isUnit_iff_coprime]
  have h1 := power_one hn (by linarith : 0 ≤ α)
  have h2 : 1 < p := h1.trans_lt hp
  constructor
  · intro hi
    by_contra hc
    have hu := Nat.minFac_prime h2.ne'
    have ht : p.minFac ≤ powerAt n α := by
      refine Nat.le_floor (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn : (1:ℝ) ≤ (n:ℝ)) ha))
      rw [←Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast
        (Nat.minFac_sq_le_self (by omega : 0 < p) hc).trans h)
    exact Nat.not_coprime_of_dvd_of_dvd hu.one_lt (Nat.minFac_dvd p)
      (hu.dvd_factorial.mpr ht) hi
  intro hq
  rw [hq.coprime_iff_not_dvd,lawMod,hq.dvd_factorial]
  exact hp.not_ge

lemma sieve_interval (ha : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ centralZone n,
      powerAt n α < p ∧ powerAt n α < n-p := by
  filter_upwards [power_step ha 8,eventually_ge_atTop 1] with n h hn p hp
  have hh : powerAt n 1 = n := by rw [powerAt,Real.rpow_one,Nat.floor_natCast]
  rw [hh] at h
  obtain ⟨_,ha',hb'⟩ := zone_pair hp
  omega

theorem integer_marks (ha : 1/2 ≤ α) (hu : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ central n,
      (IsUnit (p : ZMod (lawMod n α)) ↔ p.Prime) ∧
      (IsUnit ((n:ZMod (lawMod n α))-(p:ZMod (lawMod n α))) ↔ (n-p).Prime) ∧
      siftMark (log p) (p:ZMod (lawMod n α)) = ZwsAudit.theta p ∧
      siftMark (log (n-p:ℕ)) ((n:ZMod (lawMod n α))-(p:ZMod (lawMod n α))) = ZwsAudit.theta (n-p) := by
  filter_upwards [sieve_interval hu,eventually_ge_atTop 1] with n h hn p hp
  rw [Coupled.central_eq hn] at hp
  have hl := (zone_pair hp).1
  have hh := h p hp
  have h1 := sieve_prime_exact hn ha hh.1 hl
  have h2 := sieve_prime_exact hn ha hh.2 (Nat.sub_le n p)
  rw [Nat.cast_sub hl] at h2
  refine ⟨h1,h2,?_,?_⟩ <;> simp [siftMark,unitFlag,ZwsAudit.theta,h1,h2,ite_mul]

#print axioms sieve_prime_exact
#print axioms sieve_interval
#print axioms integer_marks

end ZwsAudit.PrimeMark
end
