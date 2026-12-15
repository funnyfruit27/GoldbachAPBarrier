import Mathlib

/- Adapted from FixedModulusZeroClassSquare (Apache-2.0).
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/49ca6da4d784375fd8d1b5425b01e4de4047b2f2/lean/Conjectures/Goldbach/FixedModulusZeroClassSquare.lean
   Extracted finite estimates and Axer summation. The o(x) input is explicit. -/

namespace GoldbachMoebiusLog

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- Regroup the divisor sum of the Möbius function along the product of a pair. -/
private theorem sum_moebius_pairs (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N/d), (moebius d : ℝ)*f (d*m)) = f 1 := by
  classical
  let A := (Icc 1 N).sigma (fun d => Icc 1 (N/d))
  let B := (Icc 1 N).sigma Nat.divisorsAntidiagonal
  have hPair : (∑ a ∈ A, (moebius a.1 : ℝ)*f (a.1*a.2)) =
      ∑ b ∈ B, (moebius b.2.1 : ℝ)*f b.1 := by
    refine sum_bij (fun a _ => ⟨a.1*a.2, (a.1,a.2)⟩) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨hd,hm⟩ := mem_sigma.mp ha
      obtain ⟨hd₀,_⟩ := mem_Icc.mp hd
      obtain ⟨hm₀,hm₁⟩ := mem_Icc.mp hm
      have hdm : a.1*a.2 ≤ N := by
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.zero_lt_one.trans_le hd₀)).mp hm₁
      have hp : 0 < a.1*a.2 := Nat.mul_pos (Nat.zero_lt_one.trans_le hd₀) (Nat.zero_lt_one.trans_le hm₀)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,hdm⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩
    · rintro ⟨d,m⟩ _ ⟨d',m'⟩ _ h
      have hp := congrArg (fun b : Σ _ : ℕ, ℕ × ℕ => b.2) h
      change (d,m) = (d',m') at hp
      cases hp
      rfl
    · rintro ⟨n,⟨d,m⟩⟩ hb
      obtain ⟨hn,hdm⟩ := mem_sigma.mp hb
      obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hdm
      have hd := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdm)
      have hm := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdm)
      have hn₁ := (mem_Icc.mp hn).2
      have hdN : d ≤ N := (Nat.le_mul_of_pos_right _ hm).trans (he.trans_le hn₁)
      have hmN : m ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm,he])
      refine ⟨⟨d,m⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,hdN⟩,mem_Icc.mpr ⟨hm,hmN⟩⟩,?_⟩
      change (⟨d*m,(d,m)⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨n,(d,m)⟩
      rw [he]
    · intro a _
      rfl
  have hInner (n : ℕ) : (∑ a ∈ n.divisorsAntidiagonal, (moebius a.1 : ℝ)) =
      (1 : ArithmeticFunction ℝ) n := by
    rw [← coe_moebius_mul_coe_zeta,ArithmeticFunction.mul_apply]
    apply sum_congr rfl
    intro a ha
    rw [natCoe_apply,zeta_apply_ne (Nat.right_ne_zero_of_mem_divisorsAntidiagonal ha),Nat.cast_one,mul_one]
    rfl
  have hB : (∑ b ∈ B, (moebius b.2.1 : ℝ)*f b.1) = f 1 := by
    dsimp only [B]
    rw [sum_sigma]
    simp_rw [← sum_mul,hInner,ArithmeticFunction.one_apply,ite_mul,one_mul,zero_mul]
    simp [mem_Icc,hN]
  exact (sum_sigma' _ _ _).trans (hPair.trans hB)

private theorem sum_moebius_floor (x : ℝ) (hx : 1 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ)*(⌊x/(d:ℝ)⌋₊:ℝ)) = 1 := by
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have h := sum_moebius_pairs ⌊x⌋₊ hN (fun _ => 1)
  simpa [Nat.floor_div_natCast,mul_comm] using h

private theorem sum_moebius_harmonic (x : ℝ) (hx : 1 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊,
      ((moebius d : ℝ)/(d:ℝ))*(harmonic ⌊x/(d:ℝ)⌋₊ : ℝ)) = 1 := by
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  calc
    _ = ∑ d ∈ Icc 1 ⌊x⌋₊, ∑ m ∈ Icc 1 (⌊x⌋₊/d),
        (moebius d : ℝ) * ((d*m:ℕ):ℝ)⁻¹ := by
      apply sum_congr rfl
      intro d _
      rw [Nat.floor_div_natCast,harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
      apply sum_congr rfl
      intro m _
      push_cast
      rw [mul_inv_rev,div_eq_mul_inv]
      ring
    _ = _ := by simpa using sum_moebius_pairs ⌊x⌋₊ hN (fun k => (k:ℝ)⁻¹)

private theorem abs_moebius_real_le_one (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n:=n))

private theorem floor_card_le (x : ℝ) (hx : 0 ≤ x) : ((Icc 1 ⌊x⌋₊).card : ℝ) ≤ x := by
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Nat.floor_le hx

/-- The unweighted harmonic Möbius sum is uniformly bounded. -/
theorem abs_sum_moebius_div_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ)/(d:ℝ)| ≤ 2 := by
  let S := Icc 1 ⌊x⌋₊
  let M := ∑ d ∈ S, (moebius d : ℝ)/(d:ℝ)
  let e (d : ℕ) := x/(d:ℝ)-(⌊x/(d:ℝ)⌋₊:ℝ)
  have hx₀ := zero_lt_one.trans_le hx
  have he (d : ℕ) : 0 ≤ e d ∧ e d ≤ 1 := by
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le (div_nonneg hx₀.le (Nat.cast_nonneg _)))
    · have h := Nat.lt_floor_add_one (x/(d:ℝ))
      dsimp only [e]
      linarith only [h]
  have hE : |∑ d ∈ S, (moebius d : ℝ)*e d| ≤ x := calc
    _ ≤ ∑ d ∈ S, |(moebius d : ℝ)*e d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ S, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [abs_mul,abs_of_nonneg (he d).1]
      simpa only [one_mul] using mul_le_mul (abs_moebius_real_le_one d) (he d).2 (he d).1 zero_le_one
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact floor_card_le x hx₀.le
  have hf : x*M-1 = ∑ d ∈ S, (moebius d : ℝ)*e d := by
    rw [← sum_moebius_floor x hx]
    change x*(∑ d ∈ S,(moebius d : ℝ)/(d:ℝ)) -
      (∑ d ∈ S, (moebius d : ℝ)*(⌊x/(d:ℝ)⌋₊:ℝ)) = _
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    dsimp only [e]
    ring
  have hb : |x*M| ≤ x+1 := calc
    _ = |(x*M-1)+1| := by rw [sub_add_cancel]
    _ ≤ |x*M-1|+|1| := abs_add_le _ _
    _ ≤ _ := by rw [hf,abs_one]; exact add_le_add hE le_rfl
  rw [abs_mul,abs_of_pos hx₀] at hb
  have hmul : x*|M| ≤ x*2 := by linarith only [hb,hx]
  exact (mul_le_mul_iff_left₀ hx₀).mp (by simpa only [mul_comm] using hmul)

private theorem harmonic_floor_log_error {y : ℝ} (hy : 1 ≤ y) :
    |(harmonic ⌊y⌋₊ : ℝ)-Real.log y-Real.eulerMascheroniConstant| ≤ 2/y := by
  let N := ⌊y⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff y).mpr hy
  have hN₀ : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega : N ≠ 0)
  have hy₀ := zero_lt_one.trans_le hy
  have hlo : (N:ℝ) ≤ y := Nat.floor_le hy₀.le
  have hhi : y < (N:ℝ)+1 := Nat.lt_floor_add_one y
  have h1 : Real.log (N:ℝ) ≤ Real.log y := Real.log_le_log hN₀ hlo
  have h2 : Real.log y ≤ Real.log ((N:ℝ)+1) := Real.log_le_log hy₀ hhi.le
  have h3 : Real.log (N:ℝ) < (harmonic N : ℝ)-Real.eulerMascheroniConstant := by
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
    simp only [Real.eulerMascheroniSeq',show N ≠ 0 by omega,ite_false] at h
    linarith only [h]
  have h4 : (harmonic N : ℝ)-Real.eulerMascheroniConstant < Real.log ((N:ℝ)+1) := by
    have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
    dsimp only [Real.eulerMascheroniSeq] at h
    linarith only [h]
  have hb : Real.log ((N:ℝ)+1)-Real.log (N:ℝ) ≤ (N:ℝ)⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (N:ℝ)+1) hN₀)
    rw [Real.log_div (by positivity : (N:ℝ)+1 ≠ 0) hN₀.ne',add_div,div_self hN₀.ne',add_sub_cancel_left] at h
    exact h.trans_eq (one_div _)
  have hNy : (N:ℝ)⁻¹ ≤ 2/y := by
    rw [← one_div (N:ℝ)]
    apply (div_le_div_iff₀ hN₀ hy₀).mpr
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith only [hhi,hN']
  apply le_trans _ (hb.trans hNy)
  apply abs_le.mpr
  change _ ≤ (harmonic N : ℝ)-Real.log y-Real.eulerMascheroniConstant ∧ _
  constructor <;> linarith only [h1,h2,h3,h4]

/-- A logarithmic Möbius sum has a constant bound, with no prime number theorem. -/
theorem abs_sum_moebius_log_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Icc 1 ⌊x⌋₊, ((moebius d : ℝ)/(d:ℝ))*Real.log (x/(d:ℝ))| ≤ 5 := by
  let S := Icc 1 ⌊x⌋₊
  let μd (d : ℕ) := (moebius d : ℝ)/(d:ℝ)
  let g (d : ℕ) := Real.log (x/(d:ℝ))
  let e (d : ℕ) := (harmonic ⌊x/(d:ℝ)⌋₊ : ℝ)-g d-Real.eulerMascheroniConstant
  let M := ∑ d ∈ S, μd d
  let F := ∑ d ∈ S, μd d*g d
  let E := ∑ d ∈ S, μd d*e d
  let γ := Real.eulerMascheroniConstant
  have hx₀ := zero_lt_one.trans_le hx
  have hE : |E| ≤ 2 := calc
    _ ≤ ∑ d ∈ S, |μd d*e d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ S, (2:ℝ)/x := by
      apply sum_le_sum
      intro d hd
      have hd₀ : (0:ℝ) < d := by exact_mod_cast Nat.zero_lt_one.trans_le (mem_Icc.mp hd).1
      have hdx : (d:ℝ) ≤ x :=
        (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hx₀.le)
      have hy : 1 ≤ x/(d:ℝ) := (le_div_iff₀ hd₀).mpr (by simpa only [one_mul])
      have hde : |e d| ≤ 2/(x/(d:ℝ)) := harmonic_floor_log_error hy
      have hμ : |μd d| ≤ 1/(d:ℝ) := by
        dsimp only [μd]
        rw [abs_div,abs_of_pos hd₀]
        exact div_le_div_of_nonneg_right (abs_moebius_real_le_one d) hd₀.le
      calc
        _ = |μd d| * |e d| := abs_mul _ _
        _ ≤ (1/(d:ℝ))*(2/(x/(d:ℝ))) := mul_le_mul hμ hde (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right (floor_card_le x hx₀.le) (by positivity : 0 ≤ (2:ℝ)/x)
      exact h.trans_eq (by field_simp)
  have heq : F+γ*M+E = 1 := by
    rw [← sum_moebius_harmonic x hx]
    simp only [F,M,E,mul_sum,← sum_add_distrib,μd, g,e,γ]
    apply sum_congr rfl
    intro d _
    ring
  have hγ : |γ| ≤ 1 := by
    rw [abs_of_nonneg (by have := Real.one_half_lt_eulerMascheroniConstant; dsimp only [γ]; linarith)]
    have := Real.eulerMascheroniConstant_lt_two_thirds
    dsimp only [γ]
    linarith
  have hM : |M| ≤ 2 := abs_sum_moebius_div_le hx
  have hγM : |γ*M| ≤ 2 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hγ hM (abs_nonneg _) zero_le_one
  change |F| ≤ 5
  calc
    _ = |1-(γ*M+E)| := by rw [← heq]; congr 1; ring
    _ ≤ |1|+|γ*M+E| := abs_sub _ _
    _ ≤ |1|+(|γ*M|+|E|) := add_le_add le_rfl (abs_add_le _ _)
    _ ≤ _ := by rw [abs_one]; linarith only [hγM,hE]

end
end GoldbachMoebiusLog

namespace GoldbachGrahamMoebius

open Finset Filter

lemma hc_moebius_aux_axer_aux_block_fiber_eq (N j : ℕ) (hj : 1 ≤ j) :
    (Finset.Icc 1 N).filter (fun n => N / n = j) =
      Finset.Ioc (N / (j + 1)) (N / j) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hdiv⟩
    have hnpos : 0 < n := by omega
    have hspec := (Nat.div_eq_iff hnpos).mp hdiv
    constructor
    · apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).2
      have heq : n * (j + 1) = j * n + n := by ring
      rw [heq]
      omega
    · apply (Nat.le_div_iff_mul_le hj).2
      simpa [Nat.mul_comm] using hspec.1
  · rintro ⟨hlo, hhi⟩
    have hnpos : 0 < n := (Nat.zero_le (N / (j + 1))).trans_lt hlo
    have hnN : n ≤ N := hhi.trans (Nat.div_le_self N j)
    have hmulhi : n * j ≤ N := (Nat.le_div_iff_mul_le hj).mp hhi
    have hmullo : N < n * (j + 1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp hlo
    refine ⟨⟨by omega, hnN⟩, (Nat.div_eq_iff hnpos).2 ?_⟩
    constructor
    · simpa [Nat.mul_comm] using hmulhi
    · have heq : n * (j + 1) = j * n + n := by ring
      omega

lemma hc_moebius_aux_axer_aux_high_sum_eq_fibers (N K : ℕ) (hK : 2 ≤ K) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N with N / K < n, f n) =
      ∑ j ∈ Finset.Icc 1 (K - 1),
        ∑ n ∈ Finset.Icc 1 N with N / n = j, f n := by
  symm
  rw [Finset.sum_fiberwise_eq_sum_filter]
  congr 1
  apply Finset.filter_congr
  intro n hn
  have hnIcc := Finset.mem_Icc.mp hn
  have hnpos : 0 < n := by omega
  have hqlo : 1 ≤ N / n := by
    apply (Nat.le_div_iff_mul_le hnpos).2
    simpa using hnIcc.2
  constructor
  · intro hq
    have hq' := Finset.mem_Icc.mp hq
    have hqlt : N / n < K := by omega
    have hmul : N < K * n := (Nat.div_lt_iff_lt_mul hnpos).mp hqlt
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).2
      (by simpa [Nat.mul_comm] using hmul)
  · intro hnhigh
    have hmul : N < n * K :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mp hnhigh
    have hqlt : N / n < K := (Nat.div_lt_iff_lt_mul hnpos).2
      (by simpa [Nat.mul_comm] using hmul)
    exact Finset.mem_Icc.mpr ⟨hqlo, by omega⟩

lemma hc_moebius_aux_axer_aux_block_prefix (L k : ℕ) :
    (∑ i ∈ Finset.range k, (ArithmeticFunction.moebius (L + 1 + i) : ℝ)) =
      (∑ n ∈ Finset.Icc 1 (L + k), (ArithmeticFunction.moebius n : ℝ)) -
        ∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.moebius n : ℝ) := by
  have hr := Finset.sum_Ico_eq_sum_range
    (fun n => (ArithmeticFunction.moebius n : ℝ)) (L + 1) (L + 1 + k)
  rw [show L + 1 + k - (L + 1) = k by omega] at hr
  rw [← hr]
  rw [show L + 1 + k = L + k + 1 by omega]
  rw [Finset.Ico_add_one_add_one_eq_Ioc]
  have hIcc : ∀ x : ℕ, Finset.Icc 1 x = Finset.Ioc 0 x := by
    intro x
    simpa using (Finset.Icc_succ_left_eq_Ioc (0 : ℕ) x)
  rw [hIcc (L + k), hIcc L]
  have h := Finset.sum_Ioc_consecutive
    (fun n => (ArithmeticFunction.moebius n : ℝ)) (m := 0) (n := L) (k := L + k)
    (Nat.zero_le L) (Nat.le_add_right L k)
  linarith

lemma hc_moebius_aux_axer_aux_abel_block
    (L U : ℕ) (w : ℕ → ℝ) (A : ℝ)
    (hLU : L < U)
    (hM : ∀ x, L ≤ x → x ≤ U →
      |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤ A)
    (_hw0 : 0 ≤ w (L + 1))
    (hw_nonneg : ∀ x, L < x → x ≤ U → 0 ≤ w x)
    (hw1 : w (L + 1) ≤ 1)
    (hwanti : ∀ x y, L < x → x ≤ y → y ≤ U → w y ≤ w x) :
    |∑ n ∈ Finset.Ioc L U,
      (ArithmeticFunction.moebius n : ℝ) * w n| ≤ 2 * A := by
  let g : ℕ → ℝ := fun i => if L + 1 + i ≤ U then w (L + 1 + i) else 0
  have hsum :
      (∑ n ∈ Finset.Ioc L U,
        (ArithmeticFunction.moebius n : ℝ) * w n) =
      ∑ i ∈ Finset.range (U - L),
        (ArithmeticFunction.moebius (L + 1 + i) : ℝ) * g i := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc]
    rw [Finset.sum_Ico_eq_sum_range]
    rw [show U + 1 - (L + 1) = U - L by omega]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < U - L := Finset.mem_range.mp hi
    have hiu : L + 1 + i ≤ U := by omega
    simp [g, hiu]
  have hA : 0 ≤ A := (abs_nonneg _).trans (hM L le_rfl hLU.le)
  have hprefix : ∀ k ≤ U - L,
      |∑ i ∈ Finset.range k,
        (ArithmeticFunction.moebius (L + 1 + i) : ℝ)| ≤ 2 * A := by
    intro k hk
    rw [hc_moebius_aux_axer_aux_block_prefix]
    have hkU : L + k ≤ U := by omega
    calc
      |(∑ n ∈ Finset.Icc 1 (L + k), (ArithmeticFunction.moebius n : ℝ)) -
          ∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.moebius n : ℝ)| ≤
          |∑ n ∈ Finset.Icc 1 (L + k), (ArithmeticFunction.moebius n : ℝ)| +
            |∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.moebius n : ℝ)| :=
        abs_sub _ _
      _ ≤ A + A := add_le_add (hM (L + k) (by omega) hkU) (hM L le_rfl hLU.le)
      _ = 2 * A := by ring
  have hg0 : 0 ≤ g := by
    intro i
    change 0 ≤ g i
    by_cases hiu : L + 1 + i ≤ U
    · simpa [g, hiu] using hw_nonneg (L + 1 + i) (by omega) hiu
    · simp [g, hiu]
  have hg1 : g 0 ≤ 1 := by
    have hzero : L + 1 + 0 ≤ U := by omega
    simpa [g, hzero] using hw1
  have hg : AntitoneOn g (Set.Iio (U - L)) := by
    intro x hx y hy hxy
    have hx' : x < U - L := hx
    have hy' : y < U - L := hy
    have hxu : L + 1 + x ≤ U := by omega
    have hyu : L + 1 + y ≤ U := by omega
    simp only [g, ite_eq_left hxu, ite_eq_left hyu]
    exact hwanti (L + 1 + x) (L + 1 + y) (by omega) (by omega) hyu
  have habel := Finset.abs_sum_mul_le_mul_of_abs_sum_range_le
    (f := fun i => (ArithmeticFunction.moebius (L + 1 + i) : ℝ))
    (g := g) (M := 2 * A) (n := U - L)
    hprefix hg0 hg
  rw [hsum]
  calc
    |∑ i ∈ Finset.range (U - L),
        (ArithmeticFunction.moebius (L + 1 + i) : ℝ) * g i| ≤
        (2 * A) * g 0 := habel
    _ ≤ (2 * A) * 1 := mul_le_mul_of_nonneg_left hg1 (by positivity)
    _ = 2 * A := by ring

lemma hc_moebius_aux_axer_aux_weight_bounds (N j n : ℕ) (hj : 1 ≤ j)
    (hlo : N / (j + 1) < n) (hhi : n ≤ N / j) :
    0 ≤ (N : ℝ) / n - j ∧ (N : ℝ) / n - j ≤ 1 := by
  have hnpos : 0 < n := (Nat.zero_le (N / (j + 1))).trans_lt hlo
  have hnRpos : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hmulhiNat : n * j ≤ N := (Nat.le_div_iff_mul_le hj).mp hhi
  have hmulloNat : N < n * (j + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp hlo
  have hmulhi : (n : ℝ) * j ≤ N := by exact_mod_cast hmulhiNat
  have hmullo : (N : ℝ) < (n : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast hmulloNat
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hnRpos).2
    simpa [mul_comm] using hmulhi
  · have hdivlt : (N : ℝ) / n < (j : ℝ) + 1 := by
      apply (div_lt_iff₀ hnRpos).2
      simpa [mul_comm] using hmullo
    linarith

lemma hc_moebius_aux_axer_aux_weight_anti (N j : ℕ) {m n : ℕ}
    (hlo : N / (j + 1) < m) (hmn : m ≤ n) (_hhi : n ≤ N / j) :
    (N : ℝ) / n - j ≤ (N : ℝ) / m - j := by
  have hmpos : 0 < m := (Nat.zero_le (N / (j + 1))).trans_lt hlo
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hdiv : (N : ℝ) / n ≤ (N : ℝ) / m :=
    div_le_div_of_nonneg_left (by positivity) hmRpos hmnR
  linarith

lemma hc_moebius_aux_axer_aux_divisor_identity (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius n : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) N
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta] at h
  rw [← Finset.Icc_succ_left_eq_Ioc] at h
  norm_num at h
  simpa [ArithmeticFunction.one_apply, hN] using h.symm

lemma hc_moebius_aux_axer_aux_block_div_eq (N j n : ℕ) (hj : 1 ≤ j)
    (hlo : N / (j + 1) < n) (hhi : n ≤ N / j) :
    N / n = j := by
  have hnpos : 0 < n := (Nat.zero_le (N / (j + 1))).trans_lt hlo
  have hmulhi : n * j ≤ N := (Nat.le_div_iff_mul_le hj).mp hhi
  have hmullo : N < n * (j + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp hlo
  apply (Nat.div_eq_iff hnpos).2
  constructor
  · simpa [Nat.mul_comm] using hmulhi
  · have heq : n * (j + 1) = j * n + n := by ring
    omega

lemma hc_moebius_aux_axer_aux_frac_bounds (N n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (N : ℝ) / n - ((N / n : ℕ) : ℝ) ∧
      (N : ℝ) / n - ((N / n : ℕ) : ℝ) < 1 := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx : 0 ≤ (N : ℝ) / n := div_nonneg (by positivity) hnpos.le
  have hfloor : ((N / n : ℕ) : ℝ) = ⌊(N : ℝ) / n⌋₊ := by
    rw [Nat.floor_div_eq_div]
  constructor
  · apply sub_nonneg.mpr
    rw [hfloor]
    exact Nat.floor_le hx
  · rw [hfloor]
    have := Nat.lt_floor_add_one ((N : ℝ) / n)
    linarith

lemma hc_moebius_aux_axer_aux_term_abs_le_one (N n : ℕ) (hn : 1 ≤ n) :
    |(ArithmeticFunction.moebius n : ℝ) *
      ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ 1 := by
  have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    have hi := ArithmeticFunction.abs_moebius_le_one (n := n)
    have hiR : ((|ArithmeticFunction.moebius n| : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast hi
    simpa only [Int.cast_abs] using hiR
  have hfrac := hc_moebius_aux_axer_aux_frac_bounds N n hn
  rw [abs_mul, abs_of_nonneg hfrac.1]
  calc
    |(ArithmeticFunction.moebius n : ℝ)| *
        ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) ≤
        1 * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hmu hfrac.1
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hfrac.2.le (by norm_num)
    _ = 1 := by ring

lemma hc_moebius_aux_axer_aux_finite_estimate
    (N K N₀ : ℕ) (η : ℝ)
    (hK : 2 ≤ K) (hη : 0 ≤ η) (hN : 1 ≤ N) (hKN : K * N₀ ≤ N)
    (hM : ∀ x, N₀ ≤ x →
      |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤ η * x) :
    |(Finset.Icc 1 N).sum
        (fun n => (ArithmeticFunction.moebius n : ℝ) / n)| ≤
      1 / (N : ℝ) + 1 / (K : ℝ) + 2 * (K : ℝ) * η := by
  let R : ℝ := ∑ n ∈ Finset.Icc 1 N,
    (ArithmeticFunction.moebius n : ℝ) *
      ((N : ℝ) / n - ((N / n : ℕ) : ℝ))
  let low : ℝ := ∑ n ∈ Finset.Icc 1 N with n ≤ N / K,
    (ArithmeticFunction.moebius n : ℝ) *
      ((N : ℝ) / n - ((N / n : ℕ) : ℝ))
  let high : ℝ := ∑ n ∈ Finset.Icc 1 N with N / K < n,
    (ArithmeticFunction.moebius n : ℝ) *
      ((N : ℝ) / n - ((N / n : ℕ) : ℝ))
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hKpos : 0 < K := by omega
  have hKrealpos : 0 < (K : ℝ) := by exact_mod_cast hKpos
  have hNS :
      (N : ℝ) * (Finset.Icc 1 N).sum
        (fun n => (ArithmeticFunction.moebius n : ℝ) / n) = 1 + R := by
    dsimp only [R]
    calc
      (N : ℝ) * (Finset.Icc 1 N).sum
          (fun n => (ArithmeticFunction.moebius n : ℝ) / n) =
          ∑ n ∈ Finset.Icc 1 N,
            (N : ℝ) * ((ArithmeticFunction.moebius n : ℝ) / n) := by
        rw [Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) * ((N : ℝ) / n) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [div_eq_mul_inv]
        ring
      _ = (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) * ((N / n : ℕ) : ℝ)) +
          ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.moebius n : ℝ) *
              ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n hn
        ring
      _ = 1 + ∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) *
            ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := by
        rw [hc_moebius_aux_axer_aux_divisor_identity N hN]
  have hS :
      (Finset.Icc 1 N).sum (fun n => (ArithmeticFunction.moebius n : ℝ) / n) =
        1 / (N : ℝ) + R / (N : ℝ) := by
    calc
      (Finset.Icc 1 N).sum (fun n => (ArithmeticFunction.moebius n : ℝ) / n) =
          (1 + R) / (N : ℝ) := (eq_div_iff hNpos.ne').2
            (by simpa [mul_comm] using hNS)
      _ = 1 / (N : ℝ) + R / (N : ℝ) := by ring
  have hsplit : R = low + high := by
    dsimp only [R, low, high]
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
      (fun n => n ≤ N / K)
      (fun n => (ArithmeticFunction.moebius n : ℝ) *
        ((N : ℝ) / n - ((N / n : ℕ) : ℝ)))
    simpa only [not_le] using hs.symm
  have hlowcard :
      Finset.card ((Finset.Icc 1 N).filter (fun n => n ≤ N / K)) ≤ N / K := by
    calc
      Finset.card ((Finset.Icc 1 N).filter (fun n => n ≤ N / K)) ≤
          Finset.card (Finset.Icc 1 (N / K)) := by
        apply Finset.card_le_card
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hbase := Finset.mem_Icc.mp hn'.1
        exact Finset.mem_Icc.mpr ⟨hbase.1, hn'.2⟩
      _ = N / K := by simp
  have hlow : |low| ≤ ((N / K : ℕ) : ℝ) := by
    dsimp only [low]
    calc
      |∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ N / K),
          (ArithmeticFunction.moebius n : ℝ) *
            ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ N / K),
            |(ArithmeticFunction.moebius n : ℝ) *
              ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ N / K), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact hc_moebius_aux_axer_aux_term_abs_le_one N n (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      _ = (Finset.card ((Finset.Icc 1 N).filter (fun n => n ≤ N / K)) : ℝ) := by simp
      _ ≤ ((N / K : ℕ) : ℝ) := by exact_mod_cast hlowcard
  have hinner : ∀ j ∈ Finset.Icc 1 (K - 1),
      |∑ n ∈ Finset.Icc 1 N with N / n = j,
        (ArithmeticFunction.moebius n : ℝ) *
          ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ 2 * η * (N : ℝ) := by
    intro j hjmem
    have hj : 1 ≤ j := (Finset.mem_Icc.mp hjmem).1
    rw [hc_moebius_aux_axer_aux_block_fiber_eq N j hj]
    let L := N / (j + 1)
    let U := N / j
    have heq :
        (∑ n ∈ Finset.Ioc L U,
          (ArithmeticFunction.moebius n : ℝ) *
            ((N : ℝ) / n - ((N / n : ℕ) : ℝ))) =
        ∑ n ∈ Finset.Ioc L U,
          (ArithmeticFunction.moebius n : ℝ) * ((N : ℝ) / n - j) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Ioc.mp hn
      rw [hc_moebius_aux_axer_aux_block_div_eq N j n hj hn'.1 hn'.2]
    rw [heq]
    by_cases hLU : L < U
    · have hjhi : j ≤ K - 1 := (Finset.mem_Icc.mp hjmem).2
      have hden : j + 1 ≤ K := by omega
      have hdivK : N / K ≤ N / (j + 1) := by
        apply (Nat.le_div_iff_mul_le (Nat.succ_pos j)).2
        have hmul := Nat.mul_le_mul_right (N / K) hden
        have hbase := Nat.mul_div_le N K
        have hmul' : (N / K) * (j + 1) ≤ (N / K) * K := by
          simpa [Nat.mul_comm] using hmul
        exact hmul'.trans (by simpa [Nat.mul_comm] using hbase)
      have hN₀div : N₀ ≤ N / K := by
        apply (Nat.le_div_iff_mul_le hKpos).2
        simpa [Nat.mul_comm] using hKN
      have hblockM : ∀ x, L ≤ x → x ≤ U →
          |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤
            η * (N : ℝ) := by
        intro x hxL hxU
        have hxN₀ : N₀ ≤ x := hN₀div.trans (hdivK.trans (by simpa [L] using hxL))
        have hxN : x ≤ N := by
          exact hxU.trans (by simpa [U] using Nat.div_le_self N j)
        calc
          |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤
              η * (x : ℝ) := hM x hxN₀
          _ ≤ η * (N : ℝ) := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hxN) hη
      have hw := hc_moebius_aux_axer_aux_weight_bounds N j (L + 1) hj (by omega) (by omega)
      have hbound := hc_moebius_aux_axer_aux_abel_block L U (fun n => (N : ℝ) / n - j) (η * (N : ℝ))
        hLU hblockM hw.1
        (fun x hx hxU => (hc_moebius_aux_axer_aux_weight_bounds N j x hj (by simpa [L] using hx)
          (by simpa [U] using hxU)).1)
        hw.2
        (fun x y hx hxy hy => hc_moebius_aux_axer_aux_weight_anti N j (by simpa [L] using hx) hxy
          (by simpa [U] using hy))
      simpa [mul_assoc] using hbound
    · have hUL : U ≤ L := Nat.le_of_not_gt hLU
      rw [Finset.Ioc_eq_empty_of_le hUL, Finset.sum_empty, abs_zero]
      positivity
  have hhigh : |high| ≤ 2 * (K : ℝ) * η * (N : ℝ) := by
    dsimp only [high]
    rw [hc_moebius_aux_axer_aux_high_sum_eq_fibers N K hK]
    calc
      |∑ j ∈ Finset.Icc 1 (K - 1),
          ∑ n ∈ Finset.Icc 1 N with N / n = j,
            (ArithmeticFunction.moebius n : ℝ) *
              ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤
          ∑ j ∈ Finset.Icc 1 (K - 1),
            |∑ n ∈ Finset.Icc 1 N with N / n = j,
              (ArithmeticFunction.moebius n : ℝ) *
                ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 (K - 1), 2 * η * (N : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hinner j hj
      _ = ((K - 1 : ℕ) : ℝ) * (2 * η * (N : ℝ)) := by simp
      _ ≤ (K : ℝ) * (2 * η * (N : ℝ)) := by
        gcongr
        exact_mod_cast (by omega : K - 1 ≤ K)
      _ = 2 * (K : ℝ) * η * (N : ℝ) := by ring
  have hR : |R| ≤ ((N / K : ℕ) : ℝ) + 2 * (K : ℝ) * η * (N : ℝ) := by
    rw [hsplit]
    calc
      |low + high| ≤ |low| + |high| := abs_add_le _ _
      _ ≤ ((N / K : ℕ) : ℝ) + 2 * (K : ℝ) * η * (N : ℝ) := add_le_add hlow hhigh
  have hfloorNat : (N / K) * K ≤ N := by
    simpa [Nat.mul_comm] using Nat.mul_div_le N K
  have hfloorReal : ((N / K : ℕ) : ℝ) * (K : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hfloorNat
  have hlowNorm :
      ((N / K : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (K : ℝ) := by
    apply (div_le_div_iff₀ hNpos hKrealpos).2
    simpa using hfloorReal
  rw [hS]
  calc
    |1 / (N : ℝ) + R / (N : ℝ)| ≤
        |1 / (N : ℝ)| + |R / (N : ℝ)| := abs_add_le _ _
    _ = 1 / (N : ℝ) + |R| / (N : ℝ) := by
      rw [abs_of_nonneg (by positivity), abs_div, abs_of_nonneg hNpos.le]
    _ ≤ 1 / (N : ℝ) +
        (((N / K : ℕ) : ℝ) + 2 * (K : ℝ) * η * (N : ℝ)) / (N : ℝ) := by
      gcongr
    _ = 1 / (N : ℝ) + ((N / K : ℕ) : ℝ) / (N : ℝ) +
        2 * (K : ℝ) * η := by
      field_simp [hNpos.ne']
      ring
    _ ≤ 1 / (N : ℝ) + 1 / (K : ℝ) + 2 * (K : ℝ) * η := by
      gcongr

lemma hc_moebius_aux_axer_aux_mertens_eventual_bound
    (h : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) / N)
      atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ x, N₀ ≤ x →
      |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤ η * x := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h η hη)
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  intro x hx
  have hxN : N ≤ x := (le_max_left N 1).trans hx
  have hx1 : 1 ≤ x := (le_max_right N 1).trans hx
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hdist := hN x hxN
  have hdiv : |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| /
      (x : ℝ) < η := by
    simpa [Real.dist_eq] using hdist
  exact ((div_lt_iff₀ hxpos).mp hdiv).le

theorem hc_moebius_aux_axer
    (h : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) / N)
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (Finset.Icc 1 N).sum (fun n => (ArithmeticFunction.moebius n : ℝ)/n))
      atTop (nhds 0) := by
  refine Metric.tendsto_atTop.2 ?_
  intro δ hδ
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (3 / δ)
  let K := K₀ + 2
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hKpos : 0 < K := by omega
  have hKrealpos : 0 < (K : ℝ) := by exact_mod_cast hKpos
  have hKgt : 3 / δ < (K : ℝ) := by
    exact hK₀.trans (by dsimp [K]; norm_num)
  have hthree : 3 < δ * (K : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hKgt
  have hKrecip : 1 / (K : ℝ) < δ / 3 := by
    apply (div_lt_iff₀ hKrealpos).2
    nlinarith
  let η : ℝ := δ / (12 * (K : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N₀, hN₀, hM⟩ := hc_moebius_aux_axer_aux_mertens_eventual_bound h hη
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (6 / δ)
  let B := max (K * N₀) N₁
  refine ⟨B, ?_⟩
  intro N hN
  have hKN : K * N₀ ≤ N := (le_max_left (K * N₀) N₁).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_right (K * N₀) N₁).trans hN
  have hN1 : 1 ≤ N := by
    have : 1 ≤ K * N₀ := Nat.le_trans hN₀ (Nat.le_mul_of_pos_left N₀ hKpos)
    exact this.trans hKN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN₁N : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN₁
  have hNgt : 6 / δ < (N : ℝ) := hN₁.trans_le hN₁N
  have hsix : 6 < δ * (N : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hNgt
  have hNrecip : 1 / (N : ℝ) < δ / 6 := by
    apply (div_lt_iff₀ hNpos).2
    nlinarith
  have hconst : 2 * (K : ℝ) * η = δ / 6 := by
    dsimp [η]
    field_simp [hKrealpos.ne']
    ring
  have hest := hc_moebius_aux_axer_aux_finite_estimate N K N₀ η hK hη.le hN1 hKN hM
  rw [Real.dist_eq, sub_zero]
  exact hest.trans_lt (by rw [hconst]; nlinarith)

end GoldbachGrahamMoebius

namespace GoldbachMoebiusLog

open Finset Filter ArithmeticFunction GoldbachGrahamMoebius
open scoped ArithmeticFunction.Moebius

noncomputable section

def logMoebiusSum (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((moebius n:ℝ)/(n:ℝ))*Real.log (x/(n:ℝ))

private def harmonicError (N n : ℕ) : ℝ :=
  (harmonic (N/n):ℝ)-Real.log ((N:ℝ)/(n:ℝ))-Real.eulerMascheroniConstant

private def harmonicErrorSum (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ((moebius n:ℝ)/(n:ℝ))*harmonicError N n

private theorem harmonicError_abs_mul_le {N n : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    |((moebius n:ℝ)/(n:ℝ))*harmonicError N n| ≤ 2/(N:ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_one.trans_le hn
  have hN0 : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_one.trans_le (hn.trans hN)
  have hnR : (n:ℝ) ≤ N := by exact_mod_cast hN
  have hy : 1 ≤ (N:ℝ)/(n:ℝ) := (le_div_iff₀ hn0).mpr (by simpa using hnR)
  have he := harmonic_floor_log_error hy
  rw [Nat.floor_div_eq_div] at he
  rw [abs_mul,abs_div,abs_of_pos hn0]
  calc
    _ ≤ (1/(n:ℝ))*(2/((N:ℝ)/(n:ℝ))) :=
      mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_real_le_one n) hn0.le) he
        (abs_nonneg _) (by positivity)
    _ = _ := by field_simp [hn0.ne',hN0.ne']

private theorem normalized_moebius_block_le {N a b : ℕ} (hN : 0 < N) {η C : ℝ} (hη : 0 ≤ η)
    (hC : 0 < C) (w : ℕ→ℝ)
    (hM : ∀ n, a ≤ n → n ≤ b → |∑ i∈Icc 1 n,(moebius i:ℝ)| ≤ η*(N:ℝ))
    (hw : ∀ n, a < n → n ≤ b → 0 ≤ w n ∧ w n ≤ C)
    (hA : ∀ i j, a < i → i ≤ j → j ≤ b → w j ≤ w i) :
    |(∑ n ∈ Ioc a b, (moebius n:ℝ)*w n)/(N:ℝ)| ≤ 2*η*C := by
  by_cases hab : a < b
  · have hNext : a+1 ≤ b := hab
    have hA' := hc_moebius_aux_axer_aux_abel_block a b (fun n => w n/C) (η*(N:ℝ)) hab hM
      (div_nonneg ((hw _ (Nat.lt_succ_self a) hNext).1) hC.le)
      (fun n ha hb => div_nonneg (hw n ha hb).1 hC.le)
      ((div_le_one hC).mpr ((hw _ (Nat.lt_succ_self a) hNext).2))
      (fun i j hai hij hjb => div_le_div_of_nonneg_right (hA i j hai hij hjb) hC.le)
    have he : (∑ n∈Ioc a b,(moebius n:ℝ)*(w n/C))=(∑ n∈Ioc a b,(moebius n:ℝ)*w n)/C := by
      rw [sum_div]
      apply sum_congr rfl
      intro n _
      rw [mul_div_assoc]
    have hNR : (0:ℝ) < N := by exact_mod_cast hN
    rw [he,abs_div,abs_of_pos hC] at hA'
    rw [abs_div,abs_of_pos hNR]
    have hsum := (div_le_iff₀ hC).mp hA'
    apply (div_le_iff₀ hNR).mpr
    convert hsum using 1
    ring
  · simp [Ioc_eq_empty hab, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hη) hC.le]

private theorem harmonicError_fiber_le {N K j : ℕ} (hN : 0 < N) (hK : 2 ≤ K) (hj : j∈Icc 1 (K-1))
    {η : ℝ} (hη : 0 ≤ η)
    (hM : ∀ n, N/K ≤ n → n ≤ N → |∑ i∈Icc 1 n,(moebius i:ℝ)| ≤ η*(N:ℝ)) :
    |∑ n ∈ (Icc 1 N).filter (fun n => N/n=j), ((moebius n:ℝ)/(n:ℝ))*harmonicError N n| ≤
      2*η*((K:ℝ) * |(harmonic j:ℝ)-Real.eulerMascheroniConstant|+(K:ℝ)^2) := by
  have hj₁ := (mem_Icc.mp hj).1
  have hjK : j+1 ≤ K := by have := (mem_Icc.mp hj).2; omega
  let A := N/(j+1)
  let B := N/j
  let u (n : ℕ) := (N:ℝ)/(n:ℝ)
  let v (n : ℕ) := u n*Real.log (u n)
  let γ := Real.eulerMascheroniConstant
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hM' (n : ℕ) (hnA : A ≤ n) (hnB : n ≤ B) :
      |∑ i∈Icc 1 n,(moebius i:ℝ)| ≤ η*(N:ℝ) := by
    apply hM n ((Nat.div_le_div_left hjK (Nat.succ_pos j)).trans hnA)
    exact hnB.trans (Nat.div_le_self _ _)
  have hu (n : ℕ) (ha : A < n) (hb : n ≤ B) : 1 ≤ u n ∧ u n ≤ K := by
    obtain ⟨hlo,hhi⟩ := hc_moebius_aux_axer_aux_weight_bounds N j n hj₁ ha hb
    have hjR₁ : (1:ℝ) ≤ j := by exact_mod_cast hj₁
    have hjRK : (j:ℝ)+1 ≤ K := by exact_mod_cast hjK
    constructor <;> dsimp only [u] <;> linarith only [hlo,hhi,hjR₁,hjRK]
  have hU (n m : ℕ) (hn : A < n) (hnm : n ≤ m) (_ : m ≤ B) : u m ≤ u n := by
    have hnR : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    exact div_le_div_of_nonneg_left hNR.le hnR (by exact_mod_cast hnm)
  have hUbound := normalized_moebius_block_le hN hη hK0 u hM'
    (fun n ha hb => ⟨zero_le_one.trans (hu n ha hb).1,(hu n ha hb).2⟩) hU
  have hVbound : |(∑ n∈Ioc A B,(moebius n:ℝ)*v n)/(N:ℝ)| ≤ 2*η*(K:ℝ)^2 := by
    refine normalized_moebius_block_le hN hη (sq_pos_of_pos hK0) v hM' ?_ ?_
    · intro n ha hb
      obtain ⟨h₁,h₂⟩ := hu n ha hb
      have h₃ : Real.log (u n) ≤ K :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h₁)).trans ((sub_le_self _ zero_le_one).trans h₂)
      have h₄ := Real.log_nonneg h₁
      exact ⟨mul_nonneg (zero_le_one.trans h₁) h₄, by
        simpa only [v,pow_two] using mul_le_mul h₂ h₃ h₄ hK0.le⟩
    · intro n m ha hnm hb
      have h := hU n m ha hnm hb
      have h₁ := (hu m (ha.trans_le hnm) hb).1
      exact mul_le_mul h (Real.log_le_log (zero_lt_one.trans_le h₁) h)
        (Real.log_nonneg h₁) (zero_le_one.trans (h₁.trans h))
  rw [hc_moebius_aux_axer_aux_block_fiber_eq N j hj₁]
  change |∑ n∈Ioc A B,((moebius n:ℝ)/(n:ℝ))*harmonicError N n| ≤ _
  have hEq : (∑ n∈Ioc A B,((moebius n:ℝ)/(n:ℝ))*harmonicError N n) =
      ((harmonic j:ℝ)-γ)*((∑ n∈Ioc A B,(moebius n:ℝ)*u n)/(N:ℝ))-
        (∑ n∈Ioc A B,(moebius n:ℝ)*v n)/(N:ℝ) := by
    simp_rw [sum_div,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
    have hdiv := hc_moebius_aux_axer_aux_block_div_eq N j n hj₁ ha hb
    dsimp only [harmonicError,u,v,γ]
    rw [hdiv]
    field_simp [hNR.ne',show (n:ℝ)≠0 by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt ha))]
    ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ |(harmonic j:ℝ)-γ| * (2*η*(K:ℝ))+2*η*(K:ℝ)^2 :=
      (add_le_add) (mul_le_mul_of_nonneg_left hUbound (abs_nonneg _)) hVbound
    _ = _ := by ring

variable (hc_moebius_aux_mu_littleO :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) / N)
      atTop (nhds 0))
include hc_moebius_aux_mu_littleO

private theorem harmonicErrorSum_tendsto_zero : Tendsto harmonicErrorSum atTop (nhds 0) := by
  refine Metric.tendsto_atTop.2 ?_
  intro δ hδ
  obtain ⟨K₀,hK₀⟩ := exists_nat_gt (4/δ)
  let K := K₀+2
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKlarge : 4/δ < (K:ℝ) := hK₀.trans (by dsimp [K]; norm_num)
  have hSmall : 2/(K:ℝ)<δ/2 := by
    apply (div_lt_iff₀ hK0).2
    nlinarith only [(div_lt_iff₀ hδ).mp hKlarge]
  let D : ℝ := ∑ j∈ Icc 1 (K-1), ((K:ℝ) * |(harmonic j:ℝ)-Real.eulerMascheroniConstant|+(K:ℝ)^2)
  have hD : 0 ≤ D := by
    dsimp only [D]
    apply Finset.sum_nonneg
    intro j _
    positivity
  let η := δ/(4*(D+1))
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨N₀,hN₀,hM⟩ := hc_moebius_aux_axer_aux_mertens_eventual_bound hc_moebius_aux_mu_littleO hη
  refine ⟨K*N₀,fun N hN => ?_⟩
  have hKM : N₀ ≤ N/K := (Nat.le_div_iff_mul_le (by omega : 0 < K)).2 (by simpa [Nat.mul_comm] using hN)
  have hNpos : 0 < N := (Nat.mul_pos (by omega) (Nat.zero_lt_one.trans_le hN₀)).trans_le hN
  have hNR : (0:ℝ) < N := by exact_mod_cast hNpos
  let F (n : ℕ) := ((moebius n:ℝ)/(n:ℝ))*harmonicError N n
  let S := Icc 1 N
  have hM' (m : ℕ) (h₁ : N/K ≤ m) (h₂ : m ≤ N) : |∑ n∈Icc 1 m,(moebius n:ℝ)| ≤ η*(N:ℝ) :=
    (hM m (hKM.trans h₁)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₂) hη.le)
  have hLow : |∑ n∈S.filter (fun n => n ≤ N/K),F n| ≤ 2/(K:ℝ) := by
    have hSet : S.filter (fun n => n ≤ N/K)=Icc 1 (N/K) := by
      ext n
      simp only [S,mem_filter,mem_Icc]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,h.2⟩⟩
    rw [hSet]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _∈Icc 1 (N/K), (2:ℝ)/(N:ℝ) :=
        sum_le_sum fun n hn => harmonicError_abs_mul_le (mem_Icc.mp hn).1
          ((mem_Icc.mp hn).2.trans (Nat.div_le_self _ _))
      _ = ((N/K:ℕ):ℝ)*(2/(N:ℝ)) := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      _ ≤ _ := by
        have hh : ((N/K:ℕ):ℝ)*(K:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N K
        apply (le_div_iff₀ hK0).mpr
        rw [show ((N/K:ℕ):ℝ)*(2/(N:ℝ))*(K:ℝ)=(((N/K:ℕ):ℝ)*(K:ℝ))*(2/(N:ℝ)) by ring]
        exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (mul_div_cancel₀ _ hNR.ne')
  have hHigh : |∑ n∈S.filter (fun n => N/K < n),F n| ≤ 2*η*D := by
    rw [hc_moebius_aux_axer_aux_high_sum_eq_fibers N K hK F]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Icc 1 (K-1), (2*η)*((K:ℝ) * |(harmonic j:ℝ)-Real.eulerMascheroniConstant|+(K:ℝ)^2) :=
        sum_le_sum fun j hj => harmonicError_fiber_le hNpos hK hj hη.le hM'
      _ = _ := by simp only [D,Finset.mul_sum]
  have hEq : harmonicErrorSum N = (∑ n∈S.filter (fun n => n ≤ N/K),F n)+
      (∑ n∈S.filter (fun n => N/K < n),F n) := by
    simpa only [harmonicErrorSum,S,F,not_le] using
      (sum_filter_add_sum_filter_not S (fun n => n ≤ N/K) F).symm
  have hTiny : 2*η*D ≤ δ/2 := by
    dsimp only [η]
    have hDen : 0 < D+1 := by positivity
    calc
      _ = (δ/2*D)/(D+1) := by field_simp [hDen.ne']; ring
      _ ≤ _ := (div_le_iff₀ hDen).mpr (by nlinarith only [hδ])
  rw [Real.dist_eq,sub_zero,hEq]
  exact ((abs_add_le _ _).trans (add_le_add hLow hHigh)).trans_lt (by linarith only [hSmall,hTiny])

/-- Qualitative PNT suffices for the nonshifted logarithmic Möbius sum. -/
theorem tendsto_logMoebiusSum_one_nat : Tendsto (fun N : ℕ => logMoebiusSum N) atTop (nhds 1) := by
  let M (N : ℕ) := ∑ n∈Icc 1 N,(moebius n:ℝ)/(n:ℝ)
  have hM : Tendsto M atTop (nhds 0) := hc_moebius_aux_axer hc_moebius_aux_mu_littleO
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=Real.eulerMascheroniConstant)).mul hM |>.add (harmonicErrorSum_tendsto_zero hc_moebius_aux_mu_littleO))
  simp only [mul_zero,add_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hId := sum_moebius_harmonic (N:ℝ) (by exact_mod_cast hN)
  simp only [Nat.floor_natCast,Nat.floor_div_eq_div] at hId
  have hsum : logMoebiusSum N+Real.eulerMascheroniConstant*M N+harmonicErrorSum N=1 := by
    rw [logMoebiusSum,Nat.floor_natCast,harmonicErrorSum]
    dsimp only [M]
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib,←hId]
    apply sum_congr rfl
    intro n _
    dsimp only [harmonicError]
    ring
  linarith only [hsum]

/-- The real-cutoff form used by the scaled sieve Laplace argument. -/
theorem tendsto_logMoebiusSum_one : Tendsto logMoebiusSum atTop (nhds 1) := by
  have hN : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hF := (tendsto_logMoebiusSum_one_nat hc_moebius_aux_mu_littleO).comp hN
  have he : Tendsto (fun x : ℝ => logMoebiusSum x-logMoebiusSum (⌊x⌋₊:ℕ)) atTop (nhds 0) := by
    have hInv := (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 2).comp hN
    apply squeeze_zero_norm' ?_ hInv
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    let N := ⌊x⌋₊
    have hN₁ : 1 ≤ N := Nat.le_floor hx
    have hNpos : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_one.trans_le hN₁
    have hNx : (N:ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
    have heq : logMoebiusSum x-logMoebiusSum (N:ℕ) =
        Real.log (x/(N:ℝ))*(∑ n∈Icc 1 N,(moebius n:ℝ)/(n:ℝ)) := by
      rw [logMoebiusSum,logMoebiusSum,Nat.floor_natCast]
      change (∑ n∈Icc 1 N,((moebius n:ℝ)/(n:ℝ))*Real.log (x/(n:ℝ))) - _ = _
      rw [←sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le (mem_Icc.mp hn).1)
      rw [Real.log_div (by positivity : x≠0) hn0.ne',Real.log_div hNpos.ne' hn0.ne',
        Real.log_div (by positivity : x≠0) hNpos.ne']
      ring
    rw [Function.comp_apply,Real.norm_eq_abs,heq,abs_mul,abs_of_nonneg (Real.log_nonneg (by
      exact (one_le_div hNpos).2 hNx))]
    have hlog : Real.log (x/(N:ℝ)) ≤ 1/(N:ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le hx) hNpos)
      apply h.trans
      have hxx : x ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one x).le
      have hb := div_le_div_of_nonneg_right hxx hNpos.le
      rw [add_div,div_self hNpos.ne'] at hb
      linarith only [hb]
    have hM := abs_sum_moebius_div_le (x:=(N:ℝ)) (by exact_mod_cast hN₁)
    simp only [Nat.floor_natCast] at hM
    exact (mul_le_mul hlog hM (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h := he.add hF
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h

end
end GoldbachMoebiusLog

#print axioms GoldbachGrahamMoebius.hc_moebius_aux_axer
#print axioms GoldbachMoebiusLog.tendsto_logMoebiusSum_one
