import ZwsCheckPrimeMarkScale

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

lemma interval_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ D Q : ℕ, 4 ≤ D → D ≤ Q →
     log D * (∑ r ∈ later D Q, (r:ℝ)⁻¹) ≤ log Q - log D + 2*C := by
  obtain ⟨_,_,C,hc,_,h⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  refine ⟨C,hc,?_⟩
  intro D Q hd hq
  have h0 (x : ℕ) (hx : 3 ≤ x) :
      |(∑ r ∈ Cap.primesTo x, Real.log r / (r:ℝ)) - Real.log x| ≤ C := by
    simpa only [Cap.primesTo,Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.filter_eq]
      using (h x hx).1
  have hx : Cap.primesTo D ⊆ Cap.primesTo Q :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl hq)
  rw [mul_sum]
  calc
    _ ≤ ∑ r ∈ later D Q, log r / (r:ℝ) :=
      sum_le_sum fun r hr => by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (log_order (in_later.mp hr).2.1.le) (by positivity)
    _ ≤ _ := by
      rw [later,sum_sdiff_eq_sub hx]
      linarith only [(abs_le.mp (h0 D (by omega))).1,(abs_le.mp (h0 Q (by omega))).2]

theorem edge_price (hk : 6 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      (∑ r ∈ later (ceilingAt n k) (standard n), (r:ℝ)⁻¹) ≤ 640 / 2^k := by
  obtain ⟨C,hc,h⟩ := interval_mass
  filter_upwards [cut_ge_nat k 4, logNatTop.eventually (eventually_ge_atTop
    ((log 2 + 2*C) * (2:ℝ)^k))] with n hz hl
  obtain ⟨hd,hdq,_⟩ := scale_safe hk hz
  have hp := hz.trans ((cut_dec n hk).trans hd)
  have hu := Real.log_pos (show (1:ℝ) < ceilingAt n k by exact_mod_cast
    (by omega : 1 < ceilingAt n k))
  have he := h _ _ hp hdq
  obtain ⟨h1,h2,h3⟩ := edge_logs hk hz
  have ha := mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 2^k)
  have hb := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 2^k)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^k)]
  exact le_of_mul_le_mul_left (by linarith only [ha,hb,h2,h3,hl]) hu

#print axioms interval_mass
#print axioms edge_price

end ZwsAudit.PrimeMark
end
