import ZwsCheckRackVertical

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/-- The slack s is the free mass after reserving 1/6 for each coordinate,
including the last, dependent coordinate. -/
def body (d : ℕ) (s : ℝ) : Set (Fin d → ℝ) :=
  Set.Ici (fun _ => (1:ℝ)/6) ∩ {v | (∑ i, v i) ≤ s + d/6}

def volumeFactor (s : ℝ) (v : Fin d → ℝ) : ℝ :=
  (∏ i, 6 * v i) * (1 + 6 * (s + d/6 - ∑ i, v i))

def moment (d r : ℕ) (s : ℝ) :=
  ∫ v in body d s, volumeFactor s v ^ r

variable {s x : ℝ}
lemma compact_body (d : ℕ) (s : ℝ) : IsCompact (body d s) := by
  have hc : IsClosed (body d s) :=
    isClosed_Ici.inter (isClosed_le (f:=fun v : Fin d → ℝ => ∑ i, v i) (by fun_prop)
      continuous_const)
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a:=fun _ : Fin d => (1:ℝ)/6) (b:=fun _ => s+d/6)) hc
  intro v hv
  refine ⟨hv.1,?_⟩
  intro i
  exact le_trans (single_le_sum (f:=v) (fun j _ => le_trans (by norm_num) (hv.1 j))
    (mem_univ i)) hv.2

lemma cont_factor (s : ℝ) : Continuous (fun v : Fin d → ℝ => volumeFactor s v) := by
  unfold volumeFactor
  fun_prop

lemma moment_zero (r : ℕ) (hs : 0 ≤ s) : moment 0 r s = (1+6*s)^r := by
  have he : body 0 s = Set.univ := by
    ext v
    change ((∀ i, 1/6 ≤ v i) ∧ _ ) ↔ _
    simp [hs]
  rw [moment,he,setIntegral_univ,Measure.volume_pi_eq_dirac (fun _ : Fin 0 => (0:ℝ)),
    integral_dirac]
  simp [volumeFactor]

lemma split_body (x : ℝ) (y : Fin d → ℝ) :
    (Fin.cons x y : Fin (d+1) → ℝ) ∈ body (d+1) s ↔
      x ∈ Set.Icc (1/6) (s+1/6) ∧ y ∈ body d (s+1/6-x) := by
  change ((∀ i, 1/6 ≤ (Fin.cons x y : Fin (d+1) → ℝ) i) ∧
    (∑ i, (Fin.cons x y : Fin (d+1) → ℝ) i) ≤ s + ((d+1:ℕ):ℝ)/6) ↔
    (1/6 ≤ x ∧ x ≤ s+1/6) ∧ (∀ i, 1/6 ≤ y i) ∧ (∑ i, y i) ≤ s+1/6-x+d/6
  simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Fin.sum_univ_succ,
    Nat.cast_add,Nat.cast_one]
  constructor
  · rintro ⟨⟨hx,hy⟩,h⟩
    have hsum : (d:ℝ)/6 ≤ ∑ i, y i := by
      simpa [div_eq_mul_inv] using
        (sum_le_sum (s:=univ) (f:=fun _ : Fin d => (1:ℝ)/6) (g:=y) (fun i _ => hy i))
    exact ⟨⟨hx,by linarith⟩,hy,by linarith⟩
  · rintro ⟨⟨hx,_⟩,hy,h⟩
    exact ⟨⟨hx,hy⟩,by linarith⟩

lemma split_factor (x : ℝ) (y : Fin d → ℝ) :
    volumeFactor s (Fin.cons x y : Fin (d+1) → ℝ) =
      (6*x)*volumeFactor (s+1/6-x) y := by
  simp only [volumeFactor,Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Nat.cast_add,Nat.cast_one]
  ring

#print axioms compact_body
#print axioms cont_factor
#print axioms moment_zero
#print axioms split_body
#print axioms split_factor

end ZwsAudit.Gate
end
