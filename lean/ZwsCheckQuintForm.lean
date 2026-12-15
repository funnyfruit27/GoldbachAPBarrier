import ZwsCheckQuintBlend

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def cap (d m : ℕ) := max 0 (1 - 2 * log d / log m)
def form (d m : ℕ) := log m * cap d m ^ 5

lemma log_nn (m : ℕ) : 0 ≤ log m := by
  rcases m with _|m
  · simp
  exact log_nonneg (by exact_mod_cast (Nat.succ_pos m))

lemma form_nn (d m : ℕ) : 0 ≤ form d m :=
  mul_nonneg (log_nn _) (pow_nonneg (le_max_left ..) _)

lemma form_mono (d : ℕ) : Monotone (form d) := by
  intro m n h
  rcases le_or_gt m 1 with hm|hm
  · have he : log m = 0 := by interval_cases m <;> simp
    exact le_trans (le_of_eq (by rw [form,he,zero_mul])) (form_nn _ _)
  have h1 : 0 < log m := log_pos (by exact_mod_cast hm)
  have h2 : log m ≤ log n := log_le_log (by positivity) (by exact_mod_cast h)
  refine mul_le_mul h2 (pow_le_pow_left₀ (le_max_left ..) ?_ _) (pow_nonneg (le_max_left ..) _)
    (log_nn _)
  exact max_le_max le_rfl (sub_le_sub_left
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (log_nn _)) h1 h2) _)

lemma flat (hm : 1 < m) (h : log m ≤ 2 * log d) : form d m = 0 := by
  have hp : 0 < log m := log_pos (by exact_mod_cast hm)
  have he : 1 ≤ 2 * log d / log m := (le_div_iff₀ hp).mpr (by linarith)
  rw [form,cap,max_eq_left (sub_nonpos.mpr he)]
  norm_num

def band (n : ℕ) := Icc 1 ⌊√(n:ℝ)⌋₊

lemma level (hn : 1 < n) (hd : 1 ≤ d) :
    log (ratio n d) = log n / 2 - log d := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [ratio,log_div (by positivity) (by positivity),log_sqrt hp.le]

lemma in_band (h : d ∈ band n) :
    1 ≤ d ∧ (d:ℝ) ≤ √(n:ℝ) ∧ 1 ≤ ratio n d := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp h
  have he := (Nat.le_floor_iff (sqrt_nonneg (n:ℝ))).mp hb
  exact ⟨ha,he,(one_le_div (by positivity : (0:ℝ)<d)).mpr he⟩

lemma cleared (hn : 1 < n) (hm : m ≤ n) (hd : 1 ≤ d) (hu : d ∉ band n) :
    form d m = 0 := by
  refine le_antisymm ((form_mono d hm).trans_eq ?_) (form_nn _ _)
  have hh : √(n:ℝ) ≤ d := le_of_not_ge (fun e => hu (mem_Icc.mpr
    ⟨hd,(Nat.le_floor_iff (sqrt_nonneg _)).mpr e⟩))
  apply flat hn
  have h := log_le_log (by positivity) hh
  rw [log_sqrt (by positivity : 0 ≤ (n:ℝ))] at h
  linarith

#print axioms form_mono
#print axioms cleared

end ZwsAudit.Quint
end
