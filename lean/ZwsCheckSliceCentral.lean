import ZwsCheckGridMain
import ZwsCheckSliceLimit

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}

def plain (δ : ℝ) : (Fin (k+1) → ℝ) → Prop :=
  S δ (fun _ : Fin 0 => fun _ => 0) (fun _ => 0)

def full (x : ℕ) (δ : ℝ) :=
  Grid.zone (2*x) (3*x/4+1) (x-1) ((↑(2*x:ℕ):ℝ)^δ)

def layer (x : ℕ) (δ : ℝ) (k : ℕ) :=
  (full x δ).filter (fun m => Grid.rank m = k+1)

lemma plain_iff (v : Fin (k+1) → ℝ) :
    plain δ v ↔ (∀ i, δ ≤ v i) ∧ (∑ i, v i) = 1 := by
  simp [plain,S]

lemma plain_sym (δ : ℝ) : Sym (plain (k:=k) δ) := by
  intro v e
  simp only [plain_iff,Function.comp_apply,Equiv.sum_comp e v]
  exact and_congr (show (∀ i, δ ≤ v i) ↔ ∀ i, δ ≤ v (e i) from
    ⟨fun h i => h _,fun h i => by simpa using h (e.symm i)⟩) Iff.rfl

lemma full_info (hm : m ∈ full x δ) :
    0 < m ∧ 2*m < 2*x ∧ Squarefree m ∧ ∀ q ∈ m.primeFactorsList, (↑(2*x:ℕ):ℝ)^δ ≤ q :=
  (mem_filter.mp hm).2

lemma layer_info (hx : 4 ≤ x) (hm : m ∈ layer x δ k) :
    m ∈ Ioc (x/2) x ∧ (3/4:ℝ)*x < m ∧ Squarefree m ∧ Grid.rank m = k+1 := by
  obtain ⟨hs,hk⟩ := mem_filter.mp hm
  have hi := mem_Icc.mp (mem_filter.mp hs).1
  refine ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_,(full_info hs).2.2.1,hk⟩
  have h : 3*(x:ℝ) < 4*m := by exact_mod_cast (by omega : 3*x < 4*m)
  linarith

lemma plain_coords (hx : 4 ≤ x) (hd : 0 < δ) (hp : primes v)
    (hm : num v ∈ full x δ) : plain δ (coords v (num v)) := by
  have hi := mem_Icc.mp (mem_filter.mp hm).1
  have hm' : 1 < ((num v):ℝ) := by exact_mod_cast (by omega : 1 < num v)
  have h0 : 0 < (↑(2*x:ℕ):ℝ) := by positivity
  rw [plain_iff]
  constructor
  · intro i
    have hq : v i ∈ (num v).primeFactorsList := (PrimeSimplex.ofFn hp).mem_iff.mp
      (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have h := Real.log_le_log (Real.rpow_pos_of_pos h0 δ) ((full_info hm).2.2.2 _ hq)
    rw [Real.log_rpow h0] at h
    apply (le_div_iff₀ (log_pos hm')).mpr
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith)
      (by exact_mod_cast (by omega : num v ≤ 2*x))) hd.le).trans h
  unfold coords
  rw [← sum_div,← Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne_zero),
    ← Nat.cast_prod]
  exact div_self (log_pos hm').ne'

lemma selected (hx : 4 ≤ x) (hd : 0 < δ) :
    layer x δ k ⊆ PrimeSimplex.select (plain (k:=k) δ) x := by
  intro m hm
  obtain ⟨hi,_,hs,hk⟩ := layer_info hx hm
  obtain ⟨v,_,hp,he⟩ := Grid.canonical (full_info (mem_filter.mp hm).1).1 hk
  change num v = m at he
  subst m
  exact mem_filter.mpr ⟨hi,hs,v,(num_sqfree hp).mp hs,rfl,hp,
    plain_coords hx hd hp (mem_filter.mp hm).1⟩

#print axioms plain_sym
#print axioms selected

end ZwsAudit.Slice
end
