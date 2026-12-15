import ZwsCheckPrimeMarkHarvest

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

lemma only_one (hp : beyond Q p) (hd : d ∈ p.divisors) (hh : d ≤ Q) : d = 1 := by
  by_contra hn
  obtain ⟨r,hr,ht⟩ := Nat.exists_prime_and_dvd hn
  have he := hp r hr (ht.trans (Nat.dvd_of_mem_divisors hd))
  exact he.not_ge ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) ht).trans hh)

lemma full_plain (hp : 0 < p) (hr : beyond Q p) (hd : 1 ≤ D) (hu : D ≤ Q) :
    plain D p = log p := by
  have h1 := Nat.mem_divisors.mpr ⟨one_dvd p,hp.ne'⟩
  rw [plain,sum_eq_single_of_mem 1 h1]
  · simp [hd]
  intro e he hh
  rw [ite_eq_right (fun ht => hh (only_one hr he (ht.trans hu))),mul_zero]

lemma harvest_info (hy : 65536 ≤ cut n 6) (hi : 6 ≤ i) (hj : 6 ≤ j)
    (hz : 1 ≤ cut n j) (hp : p ∈ harvest n i) :
    p ∈ Ioc (start n) (stop n) ∧ ¬ Nat.Prime p ∧ Twins.both n (cut n i) p ∧
    beyond (cut n 6) p ∧ beyond (standard n) p ∧ separated (standard n) (cut n j) p := by
  obtain ⟨r,hr,ht⟩ := mem_biUnion.mp hp
  obtain ⟨hpr,_,hx,_,hb⟩ := grower_scale hy hj hr
  obtain ⟨hm,ha,s,hs,hlt,rfl⟩ := crop_info hpr hb ht
  have hq : cut n 6 ≤ standard n := by rw [std_cut]; exact cut_dec n (by decide)
  have hc : standard n ≤ standard n * cut n j := Nat.le_mul_of_pos_right _ hz
  have h0 : beyond (standard n * cut n j) (r*s) := by
    intro t htp hd
    rcases htp.dvd_mul.mp hd with h | h
    · rwa [(Nat.prime_dvd_prime_iff_eq htp hpr).mp h]
    · rw [(Nat.prime_dvd_prime_iff_eq htp hs).mp h]
      exact hx.trans hlt
  have hn : r*s < n := by
    have hh := (mem_Ioc.mp hm).2
    unfold stop at hh
    have hp := Nat.mul_pos hpr.pos hs.pos
    omega
  refine ⟨hm,?_,⟨Nat.mul_pos hpr.pos hs.pos,hn,?_,ha⟩,?_,?_,?_⟩
  · intro h
    have ht := (Nat.prime_dvd_prime_iff_eq hpr h).mp (dvd_mul_right ..)
    exact (lt_mul_of_one_lt_right hpr.pos hs.one_lt).ne ht
  · exact fun t ht hd => ((cut_dec n hi).trans (hq.trans hc)).trans_lt (h0 t ht hd)
  · exact fun t ht hd => (hq.trans hc).trans_lt (h0 t ht hd)
  · exact fun t ht hd => hc.trans_lt (h0 t ht hd)
  · intro d hd he
    rw [only_one h0 hd he,one_mul]
    exact (cut_dec n hj).trans hq

#print axioms only_one
#print axioms full_plain
#print axioms harvest_info

end ZwsAudit.PrimeMark
end
