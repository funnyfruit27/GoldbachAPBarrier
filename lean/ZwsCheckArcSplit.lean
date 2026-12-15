import ZwsCheckArcModel
import ZwsCheckFull

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

/-
SPDX-License-Identifier: Apache-2.0
Adaptation of the major-arc comparison from GoldbachBinaryMean by lixiang90
and contributors (via Goldbach-Proofs 49ca6da4). Keep the minor integral
and use the pointwise logarithmic moment, without averaging the frequency.
-/
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped ArithmeticFunction.Moebius

def integrand (X n : ℕ) (α : ℝ) : ℂ := primeExpSum X α ^ 2 * e (-α*n)
def major (X n M Y : ℕ) := majorArcIntegral (integrand X n) M ((Y:ℝ)/M)
def minor (X n M Y : ℕ) := minorArcIntegral (integrand X n) M ((Y:ℝ)/M)
def model (X n : ℕ) : ℝ := singularSeries n * ((segment n X).card:ℝ)

theorem shape (a : 1 ≤ M) (b : 2*(M:ℝ)^2 ≤ X) :
    (1:ℝ) ≤ M ∧ 2*(M:ℝ) ≤ (X:ℝ)/M := by
  have u : (1:ℝ) ≤ M := by exact_mod_cast a
  exact ⟨u,(le_div_iff₀ (by linarith : (0:ℝ)<M)).mpr (by nlinarith)⟩

theorem split_integral (X n : ℕ) (a : 1 ≤ M) (b : 2*(M:ℝ)^2 ≤ Y) :
    (weighted n X : ℂ) = major X n M Y + minor X n M Y := by
  obtain ⟨v,w⟩ := shape a b
  have he : Function.Periodic (fun α : ℝ => e (-α*n)) 1 := by
    simpa only [Int.cast_neg,Int.cast_natCast,mul_neg,neg_mul] using e_periodic_mul_int (-(n:ℤ))
  have hp : Function.Periodic (integrand X n) 1 := by
    intro α
    unfold integrand
    rw [periodic_primeExpSum X α]
    exact congrArg (_ * ·) (he α)
  have hc : Continuous (integrand X n) :=
    ((continuous_primeExpSum X).pow 2).mul (continuous_e.comp (continuous_neg.mul continuous_const))
  rw [weighted_integral]
  exact representationIntegral_eq_majorArcIntegral_add_minorArcIntegral_of_continuous hp hc v w

theorem compare_major (hn : 1 ≤ n) (ev : Even n) (hl : 1 ≤ Real.log n)
    (hx : 1 ≤ X) (hM : 2 ≤ M) (hs : 2*(M:ℝ)^2 ≤ X)
    (hy : X ≤ Y) (hy' : Y ≤ 2*X)
    {D : ℝ} (hd : 0 ≤ D)
    (hw : ∀ q ∈ Icc 1 M, ∀ a ∈ coprimeResidues q, ∀ α ∈ majorArc q a ((Y:ℝ)/M),
      ‖primeExpSum X α - (μ q:ℂ)/q.totient*mainExpSum X (α-a/q)‖ ≤ D) :
    ‖major X n M Y - (model X n:ℂ)‖ ≤ 14*(M:ℝ)^2*D + (X/Real.log M)*ceilingCost n := by
  have hlx : (X:ℝ) ≤ Y := by exact_mod_cast hy
  obtain ⟨v,w⟩ := shape (show 1≤M by omega) (hs.trans hlx)
  have hm0 : (0:ℝ)<M := by linarith
  have hn0 : (0:ℝ)<X := by exact_mod_cast hx
  have hyp := hn0.trans_le hlx
  let Q := (Y:ℝ)/M
  have hQ : 0 < Q := div_pos hyp hm0
  have hI : majorArcDenoms (M:ℝ) = Icc 1 M := by simp [majorArcDenoms]
  have h1 := norm_goldbachBinary_majorArcIntegral_sub_le X n v w (fun _ => D) (by simpa only [hI] using hw)
  rw [hI] at h1
  have he : (∑ q ∈ Icc 1 M,(q.totient:ℝ)*(D*(7*X)*(2/(q*Q)))) ≤ 14*(M:ℝ)^2*D := by
    calc
      _ ≤ ∑ _q ∈ Icc 1 M, 14*M*D := by
        apply sum_le_sum
        intro q hq
        have hq0 : (0:ℝ)<q := by exact_mod_cast (mem_Icc.mp hq).1
        calc
          _ ≤ (q:ℝ)*(D*(7*X)*(2/(q*Q))) := by gcongr; exact_mod_cast Nat.totient_le q
          _ = 14*M*D*((X:ℝ)/Y) := by dsimp [Q]; field_simp; ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hyp).mpr hlx)
      _ = _ := by simp [nsmul_eq_mul]; ring
  unfold model
  rw [Complex.ofReal_mul,Complex.ofReal_natCast]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h1.trans he) (log_major_model hn ev hl hx hM hs hy hy'))

#print axioms split_integral
#print axioms compare_major

end ZwsAudit.Arc
end
