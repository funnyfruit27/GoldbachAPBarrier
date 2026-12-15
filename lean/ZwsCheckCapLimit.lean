import ZwsCheckCapSummed

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def cost (t x : ℝ) := 4*(x-t)/(1-2*x)

theorem cost_limit (hx : x < 1/2) (hK : cost t x < K) :
    ∃ ε y : ℝ, 0 < ε ∧ 0 < y ∧ x+2*y < 1/2 ∧ slopePrice t x ε y < K := by
  let f := fun e : ℝ => (1-2*x)/4-e
  have hf : 0 < f 0 := by unfold f; linarith
  have h0 : slopePrice t x 0 (f 0) = cost t x := by
    simp only [slopePrice,f,cost,sub_zero,add_zero,one_pow]
    have hp : 0 < 1-2*x := by linarith
    field_simp
  have hg : ContinuousAt (fun e => slopePrice t x e (f e)) 0 := by
    have h1 : ContinuousAt f 0 := by unfold f; fun_prop
    unfold slopePrice
    exact (ContinuousAt.div (by fun_prop) h1 hf.ne').add continuousAt_id
  have hh : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), slopePrice t x e (f e) < K :=
    (hg.eventually (gt_mem_nhds (h0.trans_lt hK))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have hb : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < f 0 :=
    (eventually_lt_nhds hf).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,h1,h2',h3⟩ := (hh.and (hpos.and hb)).exists
  refine ⟨e,f e,h2',?_,?_,h1⟩
  · unfold f at *
    linarith
  unfold f
  linarith

theorem prime3_cap (g : Global) (ht : 0 < t) (hx : t ≤ x) (hv : Hinge.band x H)
    (hK : cost t x < K) :
    ∀ᶠ n : ℕ in atTop, Even n →
      Hinge.prime3 n (n/2) (5*n/8) t x < K * bench n := by
  have hx' : x < 1/2 := by linarith only [hv.2.1,hv.2.2]
  obtain ⟨ε,y,he,hy,hr,h⟩ := cost_limit hx' hK
  filter_upwards [joint_upper g ht hx hv hy hr he,eventually_ge_atTop 72]
    with n hn hl ev
  exact (hn ev).trans_lt (mul_lt_mul_of_pos_right h (Hinge.bench_pos hl ev))

#print axioms cost_limit
#print axioms prime3_cap

end ZwsAudit.Cap
end
