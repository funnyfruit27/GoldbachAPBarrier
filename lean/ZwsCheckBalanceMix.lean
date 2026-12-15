import ZwsCheckBalancePacket

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {S T : Finset ℕ}

def mob (d : ℕ) := (ArithmeticFunction.moebius d : ℝ)
def mix (u : ℕ) (S T : Finset ℕ) (x y : ℝ) (d : ℕ) : ℝ :=
  (if d ≤ u then mob d else 0) + x * vector S d + y * vector T d

def rawMass (n u : ℕ) := levelSum u mob (localMass n)
def rawCost (n u : ℕ) := levelSum u mob (correction n u)

def smallCoef (n u : ℕ) (S T : Finset ℕ) :=
  (1 + rawCost n u - rawMass n u * (avgLog T + bottom n u)) / (avgLog T - avgLog S)
def bigCoef (n u : ℕ) (S T : Finset ℕ) := -rawMass n u - smallCoef n u S T
def chosen (n u : ℕ) (S T : Finset ℕ) :=
  mix u S T (smallCoef n u S T) (bigCoef n u S T)

theorem mix_level (hd : u ≤ D) (S T : Finset ℕ) (x y : ℝ) (F : ℕ → ℝ) :
    levelSum D (mix u S T x y) F =
    levelSum u mob F + x * levelSum D (vector S) F + y * levelSum D (vector T) F := by
  have he : (Icc 1 D).filter (· ≤ u) = Icc 1 u := by
    ext t; rw [mem_filter,mem_Icc,mem_Icc];omega
  simp only [levelSum,mix,add_mul,sum_add_distrib,mul_assoc,mul_sum]
  congr 2
  rw [← he,sum_filter]
  exact sum_congr rfl fun d _ => by split <;> simp

theorem mix_first (hS : Packet n u D S) (hT : Packet n u D T) (x y : ℝ) :
    first u (mix u S T x y) := by
  intro d hd
  have hx := (mem_Icc.mp hd).2
  have hs : d ∉ S := fun h => hx.not_gt (hS.good d h).2.2
  have ht : d ∉ T := fun h => hx.not_gt (hT.good d h).2.2
  simp [mix,vector,hx,hs,ht,mob]

theorem coefficients (n u : ℕ) (h : avgLog S < avgLog T) :
    rawCost n u + smallCoef n u S T * (avgLog S + bottom n u) +
    bigCoef n u S T * (avgLog T + bottom n u) = -1 := by
  unfold bigCoef smallCoef
  have he := (sub_pos.mpr h).ne'
  field_simp
  ring

theorem calibrated_chosen (hd : u ≤ D) (hS : Packet n u D S) (hT : Packet n u D T)
    (h : avgLog S < avgLog T) : calibrated n u D (chosen n u S T) := by
  refine ⟨mix_first hS hT _ _,?_,?_⟩
  · rw [chosen,mix_level hd,vector_mass hS,vector_mass hT,bigCoef,rawMass]
    ring
  rw [chosen,mix_level hd,vector_cost hS,vector_cost hT]
  exact coefficients n u h

#print axioms mix_level
#print axioms mix_first
#print axioms coefficients
#print axioms calibrated_chosen

end ZwsAudit.Balance
end
