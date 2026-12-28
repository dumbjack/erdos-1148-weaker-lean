module

public import Mathlib

@[expose] public section

namespace Erdos1148

/--
The weaker property: $n = x^2 + y^2 - z^2$ such that $\max(x^2, y^2, z^2) \leq n + 2\sqrt{n}$.
-/
def erdos_1148_weaker_prop (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧
    (x ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (y ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (z ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n

private lemma sq_le_add_two_sqrt {a n : ℕ} (ha : a ^ 2 ≤ n) :
    (a ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n := by
  have ha' : (a ^ 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha
  linarith [Real.sqrt_nonneg (n : ℝ)]

/--
[Va99] reports this is 'obvious' if we replace $\leq n$ with $\leq n+2\sqrt{n}$.
-/
theorem erdos_1148.variants.weaker : ∀ n, erdos_1148_weaker_prop n := by
  intro n
  set k := Nat.sqrt n with hk_def
  have hk_le : k ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hk_lt : n < (k + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have hk_succ_sq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  set r := n - k ^ 2 with hr_def
  have hn_eq : n = k ^ 2 + r := by omega
  have hr_le : r ≤ 2 * k := by omega
  by_cases hr0 : r = 0
  · refine ⟨k, 0, 0, ?_, sq_le_add_two_sqrt hk_le, ?_, ?_⟩
    · omega
    · simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
    · simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
  · by_cases hodd : r % 2 = 1
    · set m := r / 2
      have hm_eq : r = 2 * m + 1 := by omega
      have hm_le : m + 1 ≤ k := by omega
      have hm1_sq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      have hm1_le_n : (m + 1) ^ 2 ≤ n :=
        le_trans (Nat.pow_le_pow_left hm_le 2) hk_le
      have hm_le_n : m ^ 2 ≤ n :=
        le_trans (Nat.pow_le_pow_left (by omega : m ≤ k) 2) hk_le
      refine ⟨k, m + 1, m, ?_, sq_le_add_two_sqrt hk_le,
        sq_le_add_two_sqrt hm1_le_n, sq_le_add_two_sqrt hm_le_n⟩
      omega
    · set m := r / 2
      have hm_eq : r = 2 * m := by omega
      have hm_pos : 1 ≤ m := by omega
      have hm_le : m ≤ k := by omega
      set j := k - m
      have hj_le : j + 1 ≤ k := by omega
      have hj1_sq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      have hj_le_n : j ^ 2 ≤ n :=
        le_trans (Nat.pow_le_pow_left (by omega : j ≤ k) 2) hk_le
      have hj1_le_n : (j + 1) ^ 2 ≤ n :=
        le_trans (Nat.pow_le_pow_left hj_le 2) hk_le
      have hk_real : (k : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact_mod_cast hk_le
      have hkn2 : (k : ℝ) ^ 2 + 2 ≤ (n : ℝ) := by
        have : k ^ 2 + 2 ≤ n := by omega
        exact_mod_cast this
      have hk1_bound : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ n + 2 * Real.sqrt n := by
        push_cast
        nlinarith
      refine ⟨k + 1, j, j + 1, ?_, hk1_bound,
        sq_le_add_two_sqrt hj_le_n, sq_le_add_two_sqrt hj1_le_n⟩
      omega

end Erdos1148
