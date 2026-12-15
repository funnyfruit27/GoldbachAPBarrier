import ZwsCheckBoxOne

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

def coeff (n : ℕ) (χ : DirichletCharacter ℂ q) :=
  if χ = 1 then (0:ℂ) else χ ((n : ZMod q)⁻¹)

theorem choose_unit [NeZero q] (hc : n.Coprime q) :
    ((n : ZMod q)⁻¹ * (m : ZMod q) = 1) ↔ (m : ZMod q) = (n : ZMod q) := by
  have hu := (ZMod.isUnit_iff_coprime n q).mpr hc
  refine ⟨fun h => ?_,fun h => by rw [h,ZMod.inv_mul_of_unit _ hu]⟩
  rw [← mul_one (n:ZMod q),← h,← mul_assoc,ZMod.mul_inv_of_unit _ hu,one_mul]

theorem proj_all [NeZero q] (hc : n.Coprime q) (h : m ≤ n) :
    (∑ χ : DirichletCharacter ℂ q, χ ((n : ZMod q)⁻¹) * χ (m : ZMod q)) =
      (q.totient:ℂ) * flag (n-m) q := by
  simp only [← map_mul]
  rw [DirichletCharacter.sum_characters_eq ℂ,flag]
  have he : ((n : ZMod q)⁻¹ * (m : ZMod q) = 1) ↔ q ∣ n-m :=
    (choose_unit hc).trans ((ZMod.natCast_eq_natCast_iff m n q).trans (Nat.modEq_iff_dvd' h))
  by_cases hh : q ∣ n-m <;> simp [he,hh]

theorem proj_main [NeZero q] (hc : n.Coprime q) (m : ℕ) :
    (1 : DirichletCharacter ℂ q) ((n : ZMod q)⁻¹) * (1 : DirichletCharacter ℂ q) (m : ZMod q) =
      (q.totient:ℂ) * localMass (n*m) q := by
  have hu := (ZMod.isUnit_iff_coprime n q).mpr hc
  have hi : IsUnit ((n:ZMod q)⁻¹) :=
    isUnit_of_dvd_one ⟨(n:ZMod q),(ZMod.inv_mul_of_unit _ hu).symm⟩
  have hh : (q.totient:ℂ) ≠ 0 :=
    by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [MulChar.one_apply hi,one_mul,localMass]
  by_cases hm : m.Coprime q
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime m q).mpr hm),
      ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hc,hm⟩),Complex.ofReal_inv,
      Complex.ofReal_natCast,mul_inv_cancel₀ hh]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime m q).mp hm),
    ite_eq_right (fun h => hm (Nat.coprime_mul_iff_left.mp h).2),Complex.ofReal_zero,mul_zero]

theorem project [NeZero q] (hc : n.Coprime q) (hm : m ≤ n) :
    (∑ χ : DirichletCharacter ℂ q, coeff n χ * χ (m : ZMod q)) =
      (q.totient:ℂ) * ((flag (n-m) q - localMass (n*m) q : ℝ) : ℂ) := by
  have he (χ : DirichletCharacter ℂ q) :
      coeff n χ * χ (m : ZMod q) =
       χ ((n : ZMod q)⁻¹) * χ (m:ZMod q) -
         (if χ = 1 then (1 : DirichletCharacter ℂ q) ((n:ZMod q)⁻¹) *
           (1 : DirichletCharacter ℂ q) (m:ZMod q) else 0) := by
    by_cases h : χ = 1 <;> simp [coeff,h]
  simp_rw [he]
  rw [sum_sub_distrib,proj_all hc hm,sum_ite_eq',ite_eq_left (mem_univ _),proj_main hc m,
    Complex.ofReal_sub,mul_sub]

#print axioms project

end ZwsAudit.Box
end
