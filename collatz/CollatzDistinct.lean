import Mathlib

/-! # Collatz cycle reduction to distinct odd sets -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2
def H2 : Prop := ∀ bs : List ℕ,
    let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    bs ≠ [] → (∀ d ∈ bs, 1 ≤ d) → 0 < D → ¬ D ∣ C
end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2


-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R3
-- Credit: @HrBDev

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3

/-- Remove repetitions by passing from a word to its set of odd states. -/
def H1 : Prop :=
  ∀ bs : List ℕ,
    let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    bs ≠ [] → (∀ d ∈ bs, 1 ≤ d) → 0 < D → D ∣ C →
    ∃ S : Finset ℤ, S.Nonempty ∧
    (∀ y ∈ S, 3 ≤ y ∧ y % 2 = 1) ∧
    (∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3 * x + 1 = 2 ^ b * y)

/-- The ratio to 3^card grows at most as a sixth root, with the minimum explicit. -/
def H2 : Prop :=
  ∀ S : Finset ℤ, S.Nonempty →
    (∀ y ∈ S, 3 ≤ y ∧ y % 2 = 1) →
    (∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3 * x + 1 = 2 ^ b * y) →
    ∃ e : ℕ, (∏ x ∈ S, (3 * x + 1)) = 2 ^ e * ∏ x ∈ S, x ∧
      (3 : ℤ) ^ S.card < 2 ^ e ∧
      (∀ a : ℤ, 0 < a → (∀ y ∈ S, 2 * a + 1 ≤ y) →
        a * ((2 : ℤ) ^ e) ^ 6 ≤ (a + S.card) * ((3 : ℤ) ^ S.card) ^ 6)

/-- Exclude finite predecessor sets in the resulting power interval. -/
def H3 : Prop :=
  ∀ S : Finset ℤ, 5 ≤ S.card →
    (∀ y ∈ S, 5 ≤ y ∧ y % 2 = 1) →
    (∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3 * x + 1 = 2 ^ b * y) →
    ∀ e : ℕ, (∏ x ∈ S, (3 * x + 1)) = 2 ^ e * ∏ x ∈ S, x →
      (3 : ℤ) ^ S.card < 2 ^ e →
      (∀ a : ℤ, 0 < a → (∀ y ∈ S, 2 * a + 1 ≤ y) →
        a * ((2 : ℤ) ^ e) ^ 6 ≤ (a + S.card) * ((3 : ℤ) ^ S.card) ^ 6) → False

private lemma at_least_five (k e : ℕ) (hl : (3 : ℤ) ^ k < 2 ^ e)
    (hu : 2 * ((2 : ℤ) ^ e) ^ 6 ≤ (2 + k) * ((3 : ℤ) ^ k) ^ 6) : 5 ≤ k := by
  by_contra! hk
  have he : e < 8 := by
    by_contra! h
    have ht := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2 ^ 8)
      (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) h) 6
    interval_cases k <;> norm_num at hu ht <;> omega
  revert hl hu
  interval_cases k <;> interval_cases e <;> decide

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H2 := by
  intro h₁ h₂ h₃ bs
  dsimp only
  intro hn hp hd hdiv
  obtain ⟨S, hS, odd, pred⟩ := h₁ bs hn hp hd hdiv
  obtain ⟨e, he, hl, hu⟩ := h₂ S hS odd pred
  have good : ∀ y ∈ S, 5 ≤ y ∧ y % 2 = 1 := by
    intro y hy
    obtain ⟨x, _, k, _, h⟩ := pred y hy
    have := odd y hy
    have h3 : y ≠ 3 := by
      rintro rfl
      omega
    omega
  have hm := at_least_five _ _ hl (hu 2 (by decide) (fun y hy => (good y hy).1))
  exact h₃ S hm good pred e he hl hu

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3

#print axioms OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3.main


-- Credit: @HrBDev

namespace CollatzChain

lemma count_steps (bs : List ℕ) :
    (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).1 = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, List.foldr_cons]
    exact congrArg Nat.succ ih

lemma offset_pos (bs : List ℕ) :
    0 < (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [List.cons_append, List.foldr_cons]
    exact add_pos (by positivity) (mul_pos (by positivity) ih)

end CollatzChain

open CollatzChain

private lemma walk (bs : List ℕ) (x z : ℤ)
    (hp : ∀ d ∈ bs, 1 ≤ d) (hz : 0 < z)
    (he : 2 ^ (bs.sum + 1) * z = 3 ^ (bs.length + 1) * x + (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2) :
    x % 2 = 1 ∧ (z ≠ 2 → ∃ S : Finset ℤ, x ∈ S ∧ S.card ≤ bs.length + 1 ∧
      (∀ y ∈ S, 3 ≤ y ∧ y % 2 = 1) ∧
      ∀ y : ℤ, y = z ∨ (y ∈ S ∧ y ≠ x) →
        ∃ w ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3 * w + 1 = 2 ^ b * y) := by
  induction bs generalizing x with
  | nil =>
    norm_num at he
    refine ⟨by omega, fun hn => ⟨{x}, by simp, by simp, ?_, ?_⟩⟩
    · simpa using (show 3 ≤ x ∧ x % 2 = 1 by omega)
    · intro y h
      simp at h
      exact ⟨x, by simp, 1, by decide, by rw [h]; norm_num; omega⟩
  | cons b bs ih =>
    have hb := hp b (by simp)
    have ht : ∀ d ∈ bs, 1 ≤ d := fun d hd => hp d (by simp [hd])
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    rw [List.sum_cons, Nat.add_assoc, pow_add, List.length_cons,
      pow_succ (3 : ℤ) (bs.length + 1), List.cons_append, List.foldr_cons] at he
    change 2 ^ b * 2 ^ (bs.sum + 1) * z = 3 ^ (bs.length + 1) * 3 * x +
      (3 ^ _ + 2 ^ b * C) at he
    rw [count_steps] at he
    have eq : 3 ^ (bs.length + 1) * (3 * x + 1) =
        2 ^ b * (2 ^ (bs.sum + 1) * z - C) := by linear_combination -he
    have cop : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
    obtain ⟨y, hy⟩ := (show IsCoprime ((2 : ℤ) ^ b) (3 ^ (bs.length + 1)) from
      cop.pow).dvd_of_dvd_mul_left (z := 3 * x + 1) ⟨_, eq⟩
    have hpow : (0 : ℤ) < 2 ^ b := by positivity
    have tail : 2 ^ (bs.sum + 1) * z = 3 ^ (bs.length + 1) * y + C := by
      apply mul_left_cancel₀ hpow.ne'
      rw [hy] at eq
      linear_combination -eq
    obtain ⟨oy, rest⟩ := ih y ht tail
    have even : (2 : ℤ) ∣ 3 * x + 1 := by
      rw [hy]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : b ≠ 0)) _
    refine ⟨by omega, fun hn => ?_⟩
    obtain ⟨S, ym, size, good, pred⟩ := rest hn
    have ly := (good y ym).1
    have lp : (2 : ℤ) ≤ 2 ^ b := by
      simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hb
    have lx : 3 ≤ x := by
      have := mul_le_mul lp ly (by decide) hpow.le
      omega
    refine ⟨insert x S, by simp, ?_, ?_, ?_⟩
    · have := Finset.card_insert_le x S
      rw [List.length_cons]
      omega
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hs
      · exact ⟨lx, by omega⟩
      · exact good u hs
    · intro u hu
      by_cases h : u = y
      · exact ⟨x, by simp, b, hb, h.symm ▸ hy⟩
      obtain ⟨w, hw, a, ha⟩ := pred u (by simp only [Finset.mem_insert] at hu; tauto)
      exact ⟨w, Finset.mem_insert_of_mem hw, a, ha⟩

theorem CollatzChain.states (bs : List ℕ) (hp : ∀ b ∈ bs, 1 ≤ b)
    (hd : 0 < (2 : ℤ) ^ (bs.sum + 1) - 3 ^ (bs.length + 1))
    (hdiv : (2 : ℤ) ^ (bs.sum + 1) - 3 ^ (bs.length + 1) ∣ (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2) :
    ∃ S : Finset ℤ, S.Nonempty ∧ S.card ≤ bs.length + 1 ∧
      (∀ y ∈ S, 3 ≤ y ∧ y % 2 = 1) ∧
      (∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3 * x + 1 = 2 ^ b * y) := by
  obtain ⟨x, hx⟩ := hdiv
  have hc := offset_pos bs
  rw [hx] at hc
  have hz := pos_of_mul_pos_right hc hd.le
  obtain ⟨ho, h⟩ := walk bs x x hp hz (by linear_combination -hx)
  obtain ⟨S, xm, size, good, pred⟩ := h (by omega)
  exact ⟨S, ⟨x, xm⟩, size, good, fun y hy => pred y (by tauto)⟩

theorem OMA.part1 : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3.H1 := by
  intro bs
  dsimp only
  intro _ hp hd hdiv
  obtain ⟨S, hS, _, good, pred⟩ := states bs hp hd hdiv
  exact ⟨S, hS, good, pred⟩

#print axioms OMA.part1


-- Credit: @HrBDev

lemma CollatzChain.split_unique {x y : ℤ} {a b : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (he : 2 ^ a * x = 2 ^ b * y) : x = y := by
  have aux : ∀ (u v : ℤ) (i j : ℕ), u % 2 = 1 → 2 ^ i * u = 2 ^ j * v → j ≤ i := by
    intro u v i j hu h
    by_contra! hlt
    rw [← Nat.add_sub_of_le hlt.le, pow_add, mul_assoc] at h
    have heq := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ i ≠ 0) h
    have : (2 : ℤ) ∣ u := heq.symm ▸ dvd_mul_of_dvd_left
      (dvd_pow_self _ (by omega : j - i ≠ 0)) _
    omega
  have hab := le_antisymm (aux y x b a hy he.symm) (aux x y a b hx he)
  subst b
  exact mul_left_cancel₀ (by positivity) he

private lemma telescope (S : Finset ℤ) (a : ℤ) (ha : 0 < a)
    (hs : ∀ x ∈ S, 2 * a + 1 ≤ x ∧ x % 2 = 1) :
    a * (∏ x ∈ S, (3 * x + 1)) ^ 6 ≤ (a + S.card) * (∏ x ∈ S, 3 * x) ^ 6 := by
  induction S using Finset.induction_on_min generalizing a with
  | empty => simp
  | insert x S hmin ih =>
    have hn : x ∉ S := fun h => lt_irrefl x (hmin x h)
    obtain ⟨hx, ho⟩ := hs x (by simp)
    have xp : 0 < x := by omega
    have tail := ih (a + 1) (by omega) (by
      intro y hy
      have := hs y (Finset.mem_insert_of_mem hy)
      have := hmin y hy
      omega)
    have local_bound : (x - 1) * (3*x + 1)^6 ≤ (x + 1) * (3*x)^6 := by
      rw [← sub_nonneg]
      ring_nf
      positivity
    have diff : 0 ≤ (3*x+1)^6 - (3*x)^6 := sub_nonneg.mpr
      (pow_le_pow_left₀ (by positivity) (by omega) _)
    have step : a * (3*x+1)^6 ≤ (a+1) * (3*x)^6 := by
      linarith only [local_bound, mul_nonneg (show 0 ≤ x - 1 - 2*a by omega) diff]
    rw [Finset.prod_insert hn, Finset.prod_insert hn, Finset.card_insert_of_notMem hn,
        Nat.cast_add, Nat.cast_one, mul_pow, mul_pow]
    linear_combination (∏ y ∈ S, (3*y+1))^6 * step + (3*x)^6 * tail

theorem OMA.part2 : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3.H2 := by
  intro S hS good pred
  choose! f hf b hb eq using pred
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    apply split_unique (a := b x) (b := b y) (good x hx).2 (good y hy).2
    rw [← eq x hx, ← eq y hy, he]
  have perm : S.image f = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hf) (Finset.card_image_of_injOn inj).ge
  let e := ∑ y ∈ S, b y
  have prod : (∏ x ∈ S, (3*x+1)) = 2 ^ e * ∏ x ∈ S, x := by
    calc
      _ = ∏ y ∈ S, (3 * f y + 1) := by
        simpa only [perm] using (Finset.prod_image (f := fun x => 3*x+1) inj)
      _ = ∏ y ∈ S, (2 ^ b y * y) := Finset.prod_congr rfl eq
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have pos : 0 < ∏ x ∈ S, x := Finset.prod_pos fun x hx => by
    have := good x hx
    omega
  refine ⟨e, prod, ?_, ?_⟩
  · apply (mul_lt_mul_iff_left₀ pos).mp
    rw [← prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_lt_prod_of_nonempty (fun x hx => by have := good x hx; omega)
      (fun x _ => by omega) hS
  · intro a ha lower
    have hu := telescope S a ha (fun y hy => ⟨lower y hy, (good y hy).2⟩)
    rw [prod, Finset.prod_mul_distrib, Finset.prod_const, mul_pow, mul_pow,
      ← mul_assoc, ← mul_assoc] at hu
    exact (mul_le_mul_iff_left₀ (pow_pos pos 6)).mp hu

#print axioms OMA.part2

theorem CollatzDistinctReduction : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3.H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H2 :=
  OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3.main OMA.part1 OMA.part2

#print axioms CollatzDistinctReduction