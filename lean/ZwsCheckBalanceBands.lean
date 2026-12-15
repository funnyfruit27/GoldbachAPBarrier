import ZwsCheckBalancePacket

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def band (n v : ℕ) := (samples v (2*v)).filter (fun p => n.Coprime p)

theorem theta_total (m : ℕ) :
    thetaAP m 1 0 = ∑ p ∈ samples 0 m, Real.log p := by
  rw [thetaAP_eq_sum_Ioc,Nat.floor_natCast,samples]
  refine sum_congr ?_ (fun p _ => rfl)
  ext p
  simp [Nat.ModEq,Nat.mod_one]

theorem theta_difference (v : ℕ) :
    (∑ p ∈ samples v (2*v), Real.log p) = thetaAP (2*v:ℕ) 1 0 - thetaAP v 1 0 := by
  have hi : samples 0 v ⊆ samples 0 (2*v) := by
    intro p hp
    simp only [samples,mem_filter,mem_Ioc] at *
    exact ⟨⟨hp.1.1,by omega⟩,hp.2⟩
  have he : samples v (2*v) = samples 0 (2*v) \ samples 0 v := by
    ext p
    simp only [samples,mem_filter,mem_Ioc,Finset.mem_sdiff]
    by_cases hp : p.Prime
    · simp only [hp,and_true]
      omega
    simp [hp]
  rw [theta_total,theta_total,he,sum_sdiff_eq_sub hi]

theorem theta_growth :
    ∀ᶠ v : ℕ in atTop, (v:ℝ) * 3 / 4 ≤ ∑ p ∈ samples v (2*v), Real.log p := by
  have ht : Tendsto (fun m : ℕ => thetaAP m 1 0 / (m:ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.totient_one,Nat.cast_one,inv_one,Function.comp_def] using
      (tendsto_thetaAP_div (q:=1) (a:=0) (by decide)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually
    (lt_mem_nhds (by norm_num : (15:ℝ)/16 < 1)))
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<17/16)),
    eventually_ge_atTop m,eventually_gt_atTop 0] with v hv h hn
  have ha := (lt_div_iff₀ (by positivity : (0:ℝ)<(2*v:ℕ))).mp (hm (2*v) (by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat] at ha
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<v)] at hv
  rw [theta_difference,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem band_packet (n v : ℕ) (hu : u ≤ v) (hd : 2*v ≤ D)
    (hs : (band n v).Nonempty) : Packet n u D (band n v) := by
  refine ⟨hs,?_,?_⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  intro p hp
  obtain ⟨hh,hc⟩ := mem_filter.mp hp
  obtain ⟨hx,hp⟩ := mem_filter.mp hh
  exact ⟨hp,hc,hu.trans_lt (mem_Ioc.mp hx).1⟩

theorem band_floor (hn : 1 ≤ n) (hv : (v:ℝ)*3/4 ≤ ∑ p ∈ samples v (2*v), Real.log p)
    (hl : 4 * Real.log n ≤ v) (hd : 2*v ≤ n) :
    (v:ℝ) ≤ 2 * (band n v).card * Real.log n := by
  have hs : (samples v (2*v)).filter (fun p => ¬n.Coprime p) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    have h := (mem_filter.mp ha).2
    exact Nat.mem_primeFactors.mpr ⟨h,by_contra fun hh =>
      hb (h.coprime_iff_not_dvd.mpr hh).symm,by omega⟩
  have hx := log_dvd hn hs
  have ha : (∑ p ∈ band n v, Real.log p) ≤ ((band n v).card:ℝ) * Real.log n := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact Real.log_le_log (by exact_mod_cast h2.pos)
      (Nat.cast_le.mpr ((mem_Ioc.mp h1).2.trans hd))
  rw [← sum_filter_add_sum_filter_not _ (fun p => n.Coprime p)] at hv
  unfold band at ha ⊢
  linarith only [hl,hx,ha,hv]

#print axioms theta_total
#print axioms theta_difference
#print axioms theta_growth
#print axioms band_packet
#print axioms band_floor

end ZwsAudit.Balance
end
