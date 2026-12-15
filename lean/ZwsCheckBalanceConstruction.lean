import ZwsCheckBalanceBands
import ZwsCheckBalanceSup

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def active (n u : ℕ) := chosen n u (band n u) (band n (4*u))

structure Ready (n u : ℕ) : Prop where
  pos : 1 ≤ u
  limit : 8*u ≤ n
  rule : calibrated n u (8*u) (active n u)
  size : ∀ d, |active n u d| ≤ 865 * Real.log n ^ 8

theorem band_good (hu : 1 ≤ u)
    (hl : (u:ℝ) ≤ 2 * (band n v).card * Real.log n) (hx : u ≤ v)
    (hy : 2*v ≤ 8*u) : Packet n u (8*u) (band n v) := by
  apply band_packet n v hx hy
  by_contra h
  have ht : (0:ℝ) < u := by exact_mod_cast hu
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hl
  exact ht.not_ge hl

theorem prepared :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, M ≤ u → 4 * Real.log n ≤ u →
      u*u ≤ n → 8*u ≤ n → Ready n u := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp theta_growth
  refine ⟨M+1,?_⟩
  filter_upwards [prices,logNatTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
    with n h hl hn
  intro u hm hv ha hb
  have hp : 1 ≤ u := by omega
  have hx := band_floor hn (hM u (by omega)) hv (by omega)
  have ht : (u:ℝ) ≤ (4*u:ℕ) := by exact_mod_cast (show u ≤ 4*u by omega)
  have hy := ht.trans (band_floor hn (hM (4*u) (by omega)) (hv.trans ht) (by omega))
  have hS := band_good hp hx le_rfl (by omega)
  have hT := band_good hp hy (by omega) (by omega)
  have hg := two_gap hS hT hp
    (fun _ hh => (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hh).1).1).2)
    (fun _ hh => (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hh).1).1).1.le)
  have hu := avg_bound hT.inhabited
    (fun _ hh => (mem_Icc.mp (hT.contained hh)).2.trans hb)
    (fun _ hh => (mem_Icc.mp (hT.contained hh)).1)
  exact ⟨hp,hb,calibrated_chosen (by omega) hS hT (by linarith),
    chosen_size hn h hl (by omega) ha hS hT hx hy hu hg⟩

theorem quantitative (h : Ready n u) (hw : Upper n a b) (hr : GoodRows n a b K)
    (hK : 0 ≤ K) (hc : 16*u*u ≤ n) :
    |response n a b Λ + response n a b (tail u (8*u) (active n u)) - expected a b| ≤
      20760 * (u:ℝ)^2 * Real.log n ^ 9 * K := by
  have he : b+u<n := by have := hw.2; have := h.pos; have := h.limit; omega
  have hd : 8*u*u ≤ a := by
    rw [mul_assoc]
    rw [mul_assoc] at hc
    have := hw.1.lower
    omega
  refine (basic_bound hw.1 hr hK h.rule h.pos (by omega) hd he).trans ?_
  have hz : 0 ≤ Real.log n := Real.log_natCast_nonneg _
  have ht := (show (u:ℝ) + 2 ≤ 3*u by
    have : (1:ℝ) ≤ u := by exact_mod_cast h.pos
    linarith)
  refine (mul_le_mul (weight_bound h.size _) (mul_le_mul_of_nonneg_right ht
    (show 0 ≤ Real.log n * K by positivity)) (by positivity) (by positivity)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

#print axioms band_good
#print axioms prepared
#print axioms quantitative

end ZwsAudit.Balance
end
