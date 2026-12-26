import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1

-- Step OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H1.R1
-- Credit: @HrBDev
-- H1 := ∀ q : ℕ, q ≤ 300 → q % 9450 ∈ ([227, 424, 1697, 2944, 3377, 3587, 4007, 4204, 4834,    5057, 5477, 6724, 7157, 8614, 8837] : List ℕ) →     ∃ k ∈ List.range' 1 (2 ^ (3240*q+2801)),       OeisA249609.isEvil ((2 ^ (3240*q+2801)).choose k) = true

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1ee64d04b93988efd6cf8074110a5ef2a7490a50/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.lean#L644-L654 (via LTS Wiki)
open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1
open private OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.fold_certificate from OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro q hq h
  rw [Nat.mod_eq_of_lt (by omega : q < 9450)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have : q = 227 := by omega
  subst q
  -- Evaluate the falling product, then halve the bit width at each XOR fold.
  apply witness _ 26 (by decide) (by decide +kernel)
  rw [Nat.choose_eq_descFactorial_div_factorial, OeisA249609.isEvil, beq_iff_eq]
  apply OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.fold_certificate 22
  decide +kernel
