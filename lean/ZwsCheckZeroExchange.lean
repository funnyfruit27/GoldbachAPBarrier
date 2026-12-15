import ZwsCheckZeroRegion
import ZwsCheckZeroPrimes

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem swap_pair (hw : Window n a b) (hu : 1 ≤ u) (F : ℕ → ℕ → ℝ) :
    (∑ p ∈ Ioc a b, ∑ s ∈ (n-p).divisors.filter (u < ·), F p s) =
    ∑ r ∈ Icc 1 (n/u), ∑ s ∈ zone n a b u r, F (n-r*s) s := by
  let S := (Ioc a b).sigma (fun p : ℕ => (n-p).divisors.filter (u < ·))
  let T := (Icc 1 (n/u)).sigma (zone n a b u)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨(n-z.1)/z.2,z.2⟩
  let g : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨n-z.1*z.2,z.2⟩
  have hf (z) (h : z ∈ S) : f z ∈ T := by
    obtain ⟨hi,hj⟩ := mem_sigma.mp h
    exact mem_sigma.mpr (index_in hw hu hi (mem_filter.mp hj).1 (mem_filter.mp hj).2)
  have hg (z) (h : z ∈ T) : g z ∈ S := by
    obtain ⟨hi,hj⟩ := mem_sigma.mp h
    obtain ⟨h1,h2,h3,_⟩ := index_out hw (mem_Icc.mp hi).1 hj
    exact mem_sigma.mpr ⟨h1,mem_filter.mpr ⟨h2,h3⟩⟩
  have hgf (z) (h : z ∈ S) : g (f z) = z := by
    obtain ⟨hi,hj⟩ := mem_sigma.mp h
    have hl := (mem_Ioc.mp hi).2.trans hw.ab.2.2
    dsimp [g,f]
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_filter.mp hj).1),Nat.sub_sub_self hl]
  have hfg (z) (h : z ∈ T) : f (g z) = z := by
    obtain ⟨hi,hj⟩ := mem_sigma.mp h
    dsimp [f,g]
    rw [(index_out hw (mem_Icc.mp hi).1 hj).2.2.2]
  rw [sum_sigma' (σ:=fun _ => ℕ),sum_sigma' (σ:=fun _ => ℕ)]
  refine sum_bij (fun z _ => f z) hf ?_ ?_ ?_
  · intro z hz y hy he
    exact (hgf z hz).symm.trans ((congrArg g he).trans (hgf y hy))
  · intro z hz
    exact ⟨g z,hg z hz,hfg z hz⟩
  · intro z hz
    exact congrArg (fun t : Σ _ : ℕ, ℕ => F t.1 t.2) (hgf z hz).symm

def row (n a b u r : ℕ) (w f : ℕ → ℝ) :=
  ∑ s ∈ zone n a b u r, w (n-r*s) * f s

theorem full_exchange (hw : Window n a b) (hu : 1 ≤ u) (D : ℕ) (w F : ℕ → ℝ) :
    observed n a b w (Balance.both u D F) =
      ∑ r ∈ Icc 1 (n/u), profile D F r * row n a b u r w Λ := by
  let f := fun p s : ℕ => w p * (profile D F ((n-p)/s) * Λ s)
  have he : observed n a b w (Balance.both u D F) =
      ∑ p ∈ Ioc a b, ∑ s ∈ (n-p).divisors.filter (u < ·), f p s := by
    unfold f observed Balance.both
    simp only [← sum_filter,mul_sum]
  rw [he,swap_pair hw hu]
  refine sum_congr rfl fun r hr => ?_
  rw [row,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hm := (index_out hw (mem_Icc.mp hr).1 hs).2.2.2
  unfold f
  rw [hm]; ring

#print axioms swap_pair
#print axioms full_exchange

end ZwsAudit.Zero
end
