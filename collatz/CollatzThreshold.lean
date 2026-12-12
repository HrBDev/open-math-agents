import Mathlib

/-! # Arithmetic comparison for the Collatz parity reduction

Here e is the number of even steps and o the number of odd steps. The old
condition 65*(e+o) ≤ 106*e is equivalent to 65*o ≤ 41*e.
-/

namespace CollatzThreshold

private lemma spread (a : ℤ) (ha : 0 < a) (k : ℕ) :
    a^k * (a+k) ≤ a * (a+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have hk : (0 : ℤ) ≤ k := by positivity
    linear_combination (a+1) * ih + a^k * hk

theorem relax (o e : ℕ) (positive : 0 < e + o) (ratio : 65 * o ≤ 41 * e) :
    (524287 + o) * ((3 : ℤ)^o)^6 < 524287 * ((2 : ℤ)^e)^6 := by
  by_cases ho : o = 0
  · subst o
    have he : 1 < (2 : ℤ)^e := one_lt_pow₀ (by decide) (by omega)
    have h6 : 1 < ((2 : ℤ)^e)^6 := one_lt_pow₀ he (by decide)
    norm_num
    linarith
  have base : ((524288 : ℤ) * 3^6)^41 < ((2^65)^6 * 524287^41) := by decide +kernel
  have cmp := pow_lt_pow_left₀ base (by positivity) ho
  have hpow : (2 : ℤ)^(65*o) ≤ 2^(e*41) :=
    pow_le_pow_right₀ (by decide) (by omega)
  have major : ((2^65)^6 * (524287 : ℤ)^41)^o ≤ ((2^e)^6 * 524287^o)^41 := by
    rw [mul_pow, mul_pow, ← pow_mul (524287 : ℤ), Nat.mul_comm 41 o, pow_mul (524287 : ℤ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← pow_mul (2^65 : ℤ), Nat.mul_comm 6 o, pow_mul, ← pow_mul (2^e : ℤ),
      Nat.mul_comm 6 41, pow_mul, ← pow_mul (2 : ℤ) 65 o, ← pow_mul (2 : ℤ) e 41]
    exact pow_le_pow_left₀ (by positivity) hpow 6
  have q := cmp.trans_le major
  rw [← pow_mul _ 41 o, Nat.mul_comm 41 o, pow_mul] at q
  have r := (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 41 ≠ 0)).mp q
  rw [mul_pow, ← pow_mul (3 : ℤ) 6 o, Nat.mul_comm 6 o, pow_mul] at r
  apply (mul_lt_mul_iff_right₀ (by positivity : (0 : ℤ) < 524287^o)).mp
  have h := spread 524287 (by decide) o
  linear_combination 524287 * r + ((3 : ℤ)^o)^6 * h

-- A strict difference between numerical tests, without asserting realizability.
theorem different : 41 * 149 < 65 * (94 : ℕ) ∧
    (524287 + 94) * ((3 : ℤ)^94)^6 < 524287 * ((2 : ℤ)^149)^6 := by decide +kernel

#print axioms relax
#print axioms different
end CollatzThreshold
