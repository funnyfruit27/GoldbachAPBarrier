import ZwsCheckCapThree

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

def fiber (n a b u r : ℕ) :=
  (zone n a b u r).filter (fun s => (n-r*s).Coprime n)
def weighted (n a b u r : ℕ) (G : (ℕ → ℝ) → ℝ) :=
  ∑ s ∈ fiber n a b u r, theta s * G (flag (n-r*s))

def lineE (n r : ℕ) (K : ℝ) := Real.log n + 2*K * apErr (n/r)
theorem lineE_nn (n r : ℕ) (hk : 0 ≤ K) : 0 ≤ lineE n r K := by
  have := Real.log_natCast_nonneg n
  unfold lineE apErr
  positivity

theorem fiber_sum (n a b u r d : ℕ) :
    (∑ s ∈ fiber n a b u r, theta s * flag (n-r*s) d) = line n a b u r d theta := by
  rw [fiber,sum_filter,line]
  refine sum_congr rfl fun s _ => ?_
  unfold flag bit
  split_ifs <;> simp_all

theorem affine_sum (hp : primes P) (n a b u r : ℕ) (w F : ℕ → ℝ) :
    weighted n a b u r (affine P w F) =
      ∑ S ∈ P.powerset, weight P S w F * line n a b u r (modulus S) theta := by
  unfold weighted
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [← fiber_sum,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [flag_mod _ (hp.mono (mem_powerset.mp hS)),mul_left_comm]

theorem affine_model (hp : primes P) (hs : survives P n) (a b u r : ℕ) (w F : ℕ → ℝ) :
    width n a b u r * affine P w F (localMass n) =
      ∑ S ∈ P.powerset, weight P S w F * (width n a b u r / (modulus S).totient) := by
  rw [expand,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have h := hp.mono (mem_powerset.mp hS)
  have h1 := h.coprime (r:=n) (fun p h' => hs p (mem_powerset.mp hS h'))
  rw [mass_product n h,localMass,ite_eq_left h1,div_eq_mul_inv,mul_left_comm]

theorem weighted_error (hw : Window n a b) (hr : 1 ≤ r) (hc : r.Coprime n)
    (hp : primes P) (hn : survives P n) (hs : survives P r) (hx : modulus P ≤ u)
    (h : GoodTheta K) (hK : 0 ≤ K) (hu : 2 ≤ u) (hl : 1 ≤ Real.log (n/r:ℕ)) (w F : ℕ → ℝ) :
    |weighted n a b u r (affine P w F) - width n a b u r * affine P w F (localMass n)| ≤
      size P w F * lineE n r K := by
  rw [affine_sum hp,affine_model hp hn,← sum_sub_distrib,expanded_size,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => ?_)
  have he := mem_powerset.mp hS
  have hm := hp.mono he
  have hx' := (modulus_mono hp he).trans hx
  have hd : (modulus S).Coprime (n*r) := Nat.coprime_mul_iff_right.mpr
    ⟨(hm.coprime (fun p hp => hn p (he hp))).symm,(hm.coprime (fun p hp => hs p (he hp))).symm⟩
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (seq_prime_est hw hr hc (mod_pos hm) hx' hd h hK hu hl)
    (abs_nonneg _)

#print axioms weighted_error

end ZwsAudit.Flip
end
