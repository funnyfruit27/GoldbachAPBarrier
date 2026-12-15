import ZwsCheckFlipSegment

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

def sectorFee (t x : ℝ) := 4*Real.log (x/t)/(1-x)^2

theorem price_limit (hx : 0 < x) (hv : x ≤ 1/2) (hK : sectorFee t x < K) :
    ∃ ε α : ℝ, 0 < ε ∧ 0 < α ∧ α < 1/4 ∧ 4*α+x < 1 ∧
      α+1/4 < 1-x-ε ∧ price t x ε α < K := by
  let f := fun e : ℝ => (1-x)/4-e
  have hf : 0 < f 0 := by unfold f; linarith
  have hp : 0 < 1-x := by linarith
  have h0 : price t x 0 (f 0) = sectorFee t x := by
    simp only [price,f,coeff,sectorFee,sub_zero,add_zero,one_pow]
    field_simp
  have hg : ContinuousAt (fun e => price t x e (f e)) 0 := by
    have h1 : ContinuousAt f 0 := by unfold f; fun_prop
    have h2 : ContinuousAt (fun e => coeff (f e) e) 0 :=
      (ContinuousAt.div (by fun_prop) h1 hf.ne').add continuousAt_id
    exact (h2.div (by fun_prop : ContinuousAt (fun e => 1-x-e) 0)
      (by simpa using hp.ne')).mul (by fun_prop)
  have hh : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), price t x e (f e) < K :=
    (hg.eventually (gt_mem_nhds (h0.trans_lt hK))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have hb : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), e < f 0 :=
    (eventually_lt_nhds hf).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,h1,h2',h3⟩ := (hh.and (hpos.and hb)).exists
  refine ⟨e,f e,h2',?_,?_,?_,?_,h1⟩ <;> unfold f at * <;> linarith

theorem segment_cap (g : Global) (ht : 0 < t) (hx : t ≤ x) (hv : x ≤ 1/2)
    (hK : sectorFee t x < K) :
    ∀ᶠ n : ℕ in atTop, Even n → segment n t x < K*bench n := by
  obtain ⟨ε,α,he,ha,ha',hb,hα,h⟩ := price_limit (ht.trans_le hx) hv hK
  filter_upwards [segment_linear g ht hx hv ha ha' hb he hα,eventually_ge_atTop 72]
    with n hn hl ev
  exact (hn ev).trans_lt (mul_lt_mul_of_pos_right h (Hinge.bench_pos hl ev))

#print axioms segment_cap

end ZwsAudit.Flip
end
