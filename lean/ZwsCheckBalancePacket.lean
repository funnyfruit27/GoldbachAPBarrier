import ZwsCheckBalanceMain

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {S : Finset ℕ}

structure Packet (n u D : ℕ) (S : Finset ℕ) : Prop where
  inhabited : S.Nonempty
  contained : S ⊆ Icc 1 D
  good : ∀ d ∈ S, d.Prime ∧ n.Coprime d ∧ u < d

def vector (S : Finset ℕ) (d : ℕ) : ℝ :=
  if d ∈ S then (d.totient:ℝ) / S.card else 0

def avgLog (S : Finset ℕ) := (∑ d ∈ S, Real.log d) / (S.card:ℝ)
def bottom (n u : ℕ) := ∑ s ∈ Icc 1 u, Λ s * localMass n s

theorem mass_prime (hp : p.Prime) (hc : n.Coprime p) (hs : 1 ≤ s) (hl : s < p) :
    (p.totient:ℝ) * localMass n (p*s) = localMass n s := by
  have h := hp.coprime_iff_not_dvd.mpr (fun hd => hl.not_ge (Nat.le_of_dvd hs hd))
  have hφ : 0 < (p.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  rw [localMass,localMass]
  by_cases ha : n.Coprime s
  · rw [ite_eq_left (Nat.coprime_mul_iff_right.mpr ⟨hc,ha⟩),ite_eq_left ha,
      Nat.totient_mul h,Nat.cast_mul,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ hφ.ne',mul_one]
  have hb : ¬n.Coprime (p*s) := fun hv => ha (Nat.coprime_mul_iff_right.mp hv).2
  rw [ite_eq_right ha,ite_eq_right hb,mul_zero]

theorem prime_cost (hp : p.Prime) (hc : n.Coprime p) (hu : u < p) :
    (p.totient:ℝ) * correction n u p = Real.log p + bottom n u := by
  have hφ : 0 < (p.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  rw [correction,mul_add,mul_sum,bottom]
  congr 1
  · rw [mul_left_comm,localMass,ite_eq_left hc,mul_inv_cancel₀ hφ.ne',mul_one]
  exact sum_congr rfl fun s hs => by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hs
    rw [mul_left_comm,mass_prime hp hc h1 (h2.trans_lt hu)]

theorem vector_action (h : Packet n u D S) (F : ℕ → ℝ) :
    levelSum D (vector S) F = (∑ d ∈ S, (d.totient:ℝ) * F d) / S.card := by
  rw [levelSum,← sum_subset h.contained (show ∀ d ∈ Icc 1 D, d ∉ S →
    vector S d * F d = 0 from fun d _ hd => by simp [vector,hd]), Finset.sum_div]
  refine sum_congr rfl fun d hd => ?_
  rw [vector,ite_eq_left hd,div_mul_eq_mul_div]

theorem vector_mass (h : Packet n u D S) :
    levelSum D (vector S) (localMass n) = 1 := by
  rw [vector_action h]
  have hh : ∀ d ∈ S, (d.totient:ℝ) * localMass n d = 1 := by
    intro d hd
    have hp := (h.good d hd).1
    rw [localMass,ite_eq_left (h.good d hd).2.1,mul_inv_cancel₀]
    exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne'
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_one,div_self]
  exact_mod_cast (card_pos.mpr h.inhabited).ne'

theorem vector_cost (h : Packet n u D S) :
    levelSum D (vector S) (correction n u) = avgLog S + bottom n u := by
  have hh (d) (hd : d ∈ S) := prime_cost (h.good d hd).1 (h.good d hd).2.1 (h.good d hd).2.2
  rw [vector_action h,sum_congr rfl hh,sum_add_distrib,sum_const,nsmul_eq_mul,add_div,avgLog,
    mul_div_cancel_left₀]
  exact_mod_cast (card_pos.mpr h.inhabited).ne'

#print axioms mass_prime
#print axioms prime_cost
#print axioms vector_action
#print axioms vector_mass
#print axioms vector_cost

end ZwsAudit.Balance
end
