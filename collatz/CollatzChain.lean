import FormalConjectures.Wikipedia.CollatzConjecture
import CollatzDistinct
import CollatzDescent

/-! # Cycle words, finite descent, and exponent restrictions for Collatz -/

open CollatzConjecture

namespace CollatzChain

-- The exact cycle encoding requested by R1.H2.R2.H1.
def CycleWord : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → collatzStep^[k] n = n → n ≠ 1 → n ≠ 2 → n ≠ 4 →
    ∃ bs : List ℕ,
      let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
      let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
      bs ≠ [] ∧ (∀ d ∈ bs, 1 ≤ d) ∧ 0 < D ∧ D ∣ C

private lemma rotate {k m : ℕ} (hk : 0 < k) (hm : 0 < m ∧ collatzStep^[k] m = m ∧
    m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4) :
    0 < collatzStep m ∧ collatzStep^[k] (collatzStep m) = collatzStep m ∧
      collatzStep m ≠ 1 ∧ collatzStep m ≠ 2 ∧ collatzStep m ≠ 4 := by
  obtain ⟨hp, hc, h1, h2, h4⟩ := hm
  have cyc : collatzStep^[k] (collatzStep m) = collatzStep m := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hc]
  refine ⟨by simp only [collatzStep, Nat.even_iff]; split <;> omega, cyc, ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Function.iterate_succ_apply] at hc
  have stays : ∀ i, collatzStep m = 1 ∨ collatzStep m = 2 ∨ collatzStep m = 4 →
      collatzStep^[i] (collatzStep m) = 1 ∨ collatzStep^[i] (collatzStep m) = 2 ∨
      collatzStep^[i] (collatzStep m) = 4 := by
    intro i h
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h] <;> decide
  specialize stays j
  rw [hc] at stays
  omega

-- d counts initial halvings. Each odd step absorbs the next run of halvings.
private lemma encode (m t : ℕ) (hm : ¬ Even m) (ht : 2 * t = 3 * m + 1)
    (j x : ℕ) (h : collatzStep^[j] x = m) :
    ∃ (d : ℕ) (bs : List ℕ), (d = 0 ↔ ¬ Even x) ∧ d + bs.sum + bs.length = j ∧ (∀ b ∈ bs, 1 ≤ b) ∧
      (2 : ℤ)^d * (2^(bs.sum+1) * t) =
        3^(bs.length+1) * (x : ℤ) + 2^d * (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 := by
  induction j generalizing x with
  | zero =>
    change x = m at h
    subst x
    refine ⟨0, [], by simp [hm], by simp, by simp, ?_⟩
    norm_num
    omega
  | succ j ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨d, bs, hd, len, hp, he⟩ := ih (collatzStep x) h
    by_cases hx : Even x
    · have hx' : (x : ℤ) = 2 * (collatzStep x : ℤ) := by
        rw [collatzStep, if_pos hx]
        rw [Nat.even_iff] at hx
        omega
      refine ⟨d+1, bs, by simp [hx], by omega, hp, ?_⟩
      rw [hx', pow_succ (2 : ℤ) d]
      linear_combination 2 * he
    · have hev : Even (collatzStep x) := by
        rw [collatzStep, if_neg hx, Nat.even_iff]
        rw [Nat.even_iff] at hx
        omega
      have hdpos := Nat.pos_of_ne_zero (fun h0 => hd.mp h0 hev)
      refine ⟨0, d :: bs, by simp [hx], by rw [List.sum_cons, List.length_cons]; omega, ?_, ?_⟩
      · rw [List.forall_mem_cons]
        exact ⟨by omega, hp⟩
      rw [List.sum_cons, Nat.add_assoc, pow_add, List.length_cons, pow_succ (3 : ℤ) (bs.length+1),
        List.cons_append, List.foldr_cons]
      dsimp only
      rw [count_steps]
      rw [collatzStep, if_neg hx] at he
      push_cast at he
      linear_combination he

private theorem sizedWord : ∀ n k : ℕ, 0 < n → 0 < k → collatzStep^[k] n = n → n ≠ 1 → n ≠ 2 → n ≠ 4 →
    ∃ bs : List ℕ,
      let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
      let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
      bs.length + 1 + (bs.sum + 1) = k ∧ bs ≠ [] ∧ (∀ d ∈ bs, 1 ≤ d) ∧ 0 < D ∧ D ∣ C := by
  classical
  intro n k hn hk hc h1 h2 h4
  have witness : ∃ m, 0 < m ∧ collatzStep^[k] m = m ∧ m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4 :=
    ⟨n, hn, hc, h1, h2, h4⟩
  let m := Nat.find witness
  have hm : 0 < m ∧ collatzStep^[k] m = m ∧ m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4 :=
    Nat.find_spec witness
  have low : ∀ i, m ≤ collatzStep^[i] m := by
    intro i
    apply Nat.find_min' witness
    induction i with
    | zero => exact hm
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact rotate hk ih
  have mo : ¬ Even m := by
    intro h
    have := low 1
    rw [Function.iterate_one, collatzStep, if_pos h] at this
    omega
  let t := collatzStep^[2] m
  have ht : 2 * t = 3 * m + 1 := by
    have ev : Even (3 * m + 1) := by
      rw [Nat.even_iff] at mo ⊢
      omega
    change 2 * collatzStep (collatzStep m) = _
    rw [show collatzStep m = 3 * m + 1 by rw [collatzStep, if_neg mo], collatzStep, if_pos ev]
    rw [Nat.even_iff] at ev
    omega
  have odd : ¬ Even t := by
    intro h
    have hmin : m ≤ collatzStep t := low 3
    rw [collatzStep, if_pos h] at hmin
    omega
  have hk2 : 2 ≤ k := by
    by_contra! h
    have hfix := hm.2.1
    rw [show k = 1 by omega, Function.iterate_one, collatzStep, if_neg mo] at hfix
    omega
  have back : collatzStep^[k - 2] t = m := by
    unfold t
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk2, hm.2.1]
  obtain ⟨d, bs, hd, len, hp, he⟩ := encode m t mo ht _ _ back
  have := hd.mpr odd
  subst d
  simp only [pow_zero, one_mul] at he
  have ne : bs ≠ [] := by
    rintro rfl
    norm_num at he
    omega
  have eq : (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2 =
      ((2 : ℤ) ^ (bs.sum + 1) - 3 ^ (bs.length + 1)) * t := by
    linear_combination -he
  have pos := offset_pos bs
  rw [eq] at pos
  exact ⟨bs, by omega, ne, hp, pos_of_mul_pos_left pos (by positivity), t, eq⟩

theorem cycleWord : CycleWord := by
  intro n k hn hk hc h1 h2 h4
  obtain ⟨bs, _, rest⟩ := sizedWord n k hn hk hc h1 h2 h4
  exact ⟨bs, rest⟩

#print axioms cycleWord

theorem noCycle (h : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3.H3)
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (hc : collatzStep^[k] n = n) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  by_contra! bad
  obtain ⟨bs, ne, hp, hd, dv⟩ := cycleWord n k hn hk hc bad.1 bad.2.1 bad.2.2
  exact CollatzDistinctReduction h bs ne hp hd dv

def Bounded : Prop := ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ m : ℕ, collatzStep^[m] n ≤ B

theorem finish (hb : Bounded) (h : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3.H3) :
    type_of% @CollatzConjecture.collatz_conjecture := by
  intro n hn
  obtain ⟨B, bound⟩ := hb n hn
  let f : ℕ → Fin (B+1) := fun i => ⟨collatzStep^[i] n, Nat.lt_succ_of_le (bound i)⟩
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have rep : ∃ i j : ℕ, i < j ∧ collatzStep^[i] n = collatzStep^[j] n := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, congrArg Fin.val he⟩
    · exact ⟨j, i, hlt, congrArg Fin.val he.symm⟩
  obtain ⟨a, b, hab, heq⟩ := rep
  have pos : 0 < collatzStep^[a] n := by
    clear hab heq
    induction a with
    | zero => exact hn
    | succ a ih =>
      rw [Function.iterate_succ_apply']
      simp only [collatzStep, Nat.even_iff]
      split <;> omega
  have cyc : collatzStep^[b-a] (collatzStep^[a] n) = collatzStep^[a] n := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le, heq]
  rcases noCycle h _ _ pos (Nat.sub_pos_of_lt hab) cyc with h1 | h2 | h4
  · exact ⟨a, h1⟩
  · exact ⟨1+a, by rw [Function.iterate_add_apply, h2]; decide⟩
  · exact ⟨2+a, by rw [Function.iterate_add_apply, h4]; decide⟩

#print axioms finish

open CollatzDescent

private lemma reach (n : ℕ) : ∀ j, ∃ i, halves^[j] n = collatzStep^[i] n := by
    intro j
    induction j with
    | zero => exact ⟨0, rfl⟩
    | succ j ih =>
      obtain ⟨i, hi⟩ := ih
      rw [Function.iterate_succ_apply', hi]
      generalize hx : collatzStep^[i] n = x
      by_cases ev : Even x
      · refine ⟨i+1, ?_⟩
        rw [Function.iterate_succ_apply', hx, collatzStep, if_pos ev, halves, if_pos (Nat.even_iff.mp ev)]
      · have ev' : Even (3*x+1) := by rw [Nat.even_iff] at ev ⊢; omega
        refine ⟨i+1+1, ?_⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx,
          show collatzStep x = 3*x+1 by rw [collatzStep, if_neg ev], collatzStep, if_pos ev',
          halves, if_neg (mt Nat.even_iff.mpr ev)]

private lemma trapped (S : Finset ℤ) (hs : S.Nonempty)
    (good : ∀ y ∈ S, 5 ≤ y ∧ y % 2 = 1)
    (pred : ∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3*x+1 = 2^b*y) :
    ∀ i, (S.min' hs).toNat ≤ collatzStep^[i] (S.min' hs).toNat := by
  choose! f hf b hb eq using pred
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    apply split_unique (a := b x) (b := b y) (good x hx).2 (good y hy).2
    rw [← eq x hx, ← eq y hy, he]
  have perm : S.image f = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hf) (Finset.card_image_of_injOn inj).ge
  let m := (S.min' hs).toNat
  have hm := good _ (S.min'_mem hs)
  have me : (m : ℤ) = S.min' hs := Int.toNat_of_nonneg (by omega)
  let P := fun n : ℕ => ∃ y ∈ S, ∃ j : ℕ, (n : ℤ) = 2^j * y
  have pm : P m := ⟨_, S.min'_mem hs, 0, by simpa using me⟩
  have low : ∀ n, P n → m ≤ n := by
    rintro n ⟨y, hy, j, h⟩
    have := S.min'_le y hy
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := j))
      (show 0 ≤ y by omega)
    omega
  have step : ∀ n, P n → P (collatzStep n) := by
    rintro n ⟨y, hy, j, h⟩
    cases j with
    | zero =>
      simp only [pow_zero, one_mul] at h
      have ho := good y hy
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (show y ∈ S.image f by rwa [perm])
      have he := eq z hz
      rw [hzy] at he
      exact ⟨z, hz, b z, by
        rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]
        omega⟩
    | succ j =>
      rw [pow_succ', mul_assoc] at h
      exact ⟨y, hy, j, by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)]; omega⟩
  intro i
  apply low
  induction i with
  | zero => exact pm
  | succ i ih => rw [Function.iterate_succ_apply']; exact step _ ih

private lemma minimum (S : Finset ℤ) (hs : S.Nonempty)
    (good : ∀ y ∈ S, 5 ≤ y ∧ y % 2 = 1)
    (pred : ∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3*x+1 = 2^b*y) :
    ∀ y ∈ S, 2 * (524288 : ℤ) + 1 ≤ y := by
  let m := (S.min' hs).toNat
  have hm := good _ (S.min'_mem hs)
  intro y hy
  have := S.min'_le y hy
  have := (good y hy).2
  by_contra! h
  obtain ⟨j, hj⟩ := descends halves (fun _ _ => rfl) m (by omega) (by omega)
  obtain ⟨i, hi⟩ := reach m j
  rw [hi] at hj
  exact (trapped S hs good pred i).not_gt hj


private lemma spread (a : ℤ) (ha : 0 < a) (k : ℕ) :
    a^k * (a+k) ≤ a * (a+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have hk : (0 : ℤ) ≤ k := by positivity
    linear_combination (a+1) * ih + a^k * hk

set_option maxHeartbeats 1200000 in
private lemma lattice (k e : ℕ) (hk : 0 < k) (hl : (3 : ℤ)^k < 2^e)
    (hu : 524288 * ((2 : ℤ)^e)^6 ≤ (524288 + k) * ((3 : ℤ)^k)^6) :
    1054 * k < 665 * e ∧ 2301 * e < 3647 * k := by
  constructor
  · have lo : (2 : ℤ)^1054 < 3^665 := by decide +kernel
    have h := (pow_lt_pow_left₀ lo (by positivity) hk.ne').trans
      (by rw [← pow_mul, Nat.mul_comm, pow_mul]
          exact pow_lt_pow_left₀ hl (by positivity) (by decide : 665 ≠ 0) :
        ((3 : ℤ)^665)^k < (2^e)^665)
    rw [← pow_mul, ← pow_mul, Nat.mul_comm e] at h
    exact (pow_lt_pow_iff_right₀ (by decide : (1 : ℤ) < 2)).mp h
  · have base : ((2 : ℤ)^e)^6 * 524288^k ≤ (524289 * 3^6)^k := by
      apply (mul_le_mul_iff_right₀ (by decide : (0 : ℤ) < 524288)).mp
      rw [mul_pow, ← pow_mul (3 : ℤ) 6 k, Nat.mul_comm 6 k, pow_mul]
      have h := spread 524288 (by decide) k
      linear_combination 524288^k * hu + ((3 : ℤ)^k)^6 * h
    have top : ((524289 : ℤ) * 3^6)^2301 < ((2^3647)^6 * 524288^2301) := by decide +kernel
    have cmp := (pow_le_pow_left₀ (by positivity) base 2301).trans_lt
      (by rw [← pow_mul, Nat.mul_comm k, pow_mul]
          exact pow_lt_pow_left₀ top (by positivity) hk.ne' :
        (((524289 : ℤ) * 3^6)^k)^2301 < ((2^3647)^6 * 524288^2301)^k)
    rw [mul_pow, mul_pow, ← pow_mul (524288 : ℤ), Nat.mul_comm k 2301, pow_mul] at cmp
    have lt := (mul_lt_mul_iff_left₀ (by positivity : (0 : ℤ) < (524288^2301)^k)).mp cmp
    simp only [← pow_mul] at lt
    have := (pow_lt_pow_iff_right₀ (by decide : (1 : ℤ) < 2)).mp lt
    omega


/-- Any surviving set has at least 2966 distinct odd values and a restricted pair
of exponents. Both coefficients in the displayed parametrization are positive. -/
theorem restrictions (S : Finset ℤ) (hs : S.Nonempty)
    (good : ∀ y ∈ S, 5 ≤ y ∧ y % 2 = 1)
    (pred : ∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3*x+1 = 2^b*y)
    (e : ℕ) (hl : (3 : ℤ)^S.card < 2^e)
    (hu : ∀ a : ℤ, 0 < a → (∀ y ∈ S, 2 * a + 1 ≤ y) →
        a * ((2 : ℤ) ^ e) ^ 6 ≤ (a + S.card) * ((3 : ℤ) ^ S.card) ^ 6) :
    (∀ y ∈ S, 1048577 ≤ y) ∧ 2966 ≤ S.card ∧ 4701 ≤ e ∧
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ S.card = 665*u + 2301*v ∧ e = 1054*u + 3647*v := by
  have bound := minimum S hs good pred
  obtain ⟨lo, hi⟩ := lattice _ _ (Finset.card_pos.mpr hs) hl (hu 524288 (by decide) bound)
  have id : S.card = 665 * (3647*S.card - 2301*e) + 2301 * (665*e - 1054*S.card) := by omega
  have ie : e = 1054 * (3647*S.card - 2301*e) + 3647 * (665*e - 1054*S.card) := by omega
  exact ⟨bound, by omega, by omega, _, _, Nat.sub_pos_of_lt hi, Nat.sub_pos_of_lt lo, id, ie⟩

#print axioms restrictions


/-- The residual cycle exclusion after the descent and exponent bounds. -/
def Remaining : Prop :=
  ∀ (S : Finset ℤ) (u v : ℕ), 0 < u → 0 < v → S.card = 665*u + 2301*v →
    (∀ y ∈ S, 1048577 ≤ y ∧ y % 2 = 1) →
    (∀ y ∈ S, ∃ x ∈ S, ∃ b : ℕ, 1 ≤ b ∧ 3*x+1 = 2^b*y) →
    let e := 1054*u + 3647*v
    (∏ x ∈ S, (3*x+1)) = 2^e * ∏ x ∈ S, x →
    (3 : ℤ)^S.card < 2^e →
    (∀ a : ℤ, 0 < a → (∀ y ∈ S, 2*a+1 ≤ y) →
      a * ((2 : ℤ)^e)^6 ≤ (a + S.card) * ((3 : ℤ)^S.card)^6) → False

theorem reduce (hb : Bounded) (hr : Remaining) :
    type_of% @CollatzConjecture.collatz_conjecture := by
  apply finish hb
  intro S hs good pred e he hl hu
  obtain ⟨hm, _, _, u, v, h₁, h₂, hk, rfl⟩ := restrictions S (Finset.card_pos.mp (by omega)) good pred e hl hu
  exact hr S u v h₁ h₂ hk (fun y hy => ⟨hm y hy, (good y hy).2⟩) pred he hl hu

#print axioms reduce


/-- A return time in the original unaccelerated map counts both odd steps and halvings. -/
theorem shortCycle (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (limit : k < 7667)
    (hc : collatzStep^[k] n = n) : n = 1 ∨ n = 2 ∨ n = 4 := by
  by_contra! bad
  obtain ⟨bs, len, _, hp, hd, dv⟩ := sizedWord n k hn hk hc bad.1 bad.2.1 bad.2.2
  obtain ⟨S, hs, size, good, pred⟩ := states bs hp hd dv
  obtain ⟨e, _, hl, hu⟩ := OMA.part2 S hs good pred
  have strong : ∀ y ∈ S, 5 ≤ y ∧ y % 2 = 1 := by
    intro y hy
    obtain ⟨x, _, b, _, h⟩ := pred y hy
    have := good y hy
    have h3 : y ≠ 3 := by
      rintro rfl
      omega
    omega
  have count := (restrictions S hs strong pred e hl hu).2.1
  have oddSteps : 2966 ≤ bs.length + 1 := count.trans size
  have small : bs.sum + 1 ≤ 4700 := by omega
  have cmp : (2 : ℤ)^4700 < 3^2966 := by decide +kernel
  have lt := (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) small).trans_lt
    (cmp.trans_le (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 3) oddSteps))
  exact (not_lt_of_ge lt.le) (sub_pos.mp hd)

#print axioms shortCycle


private def boundedAt (n : ℕ) : Prop := ∃ B : ℕ, ∀ i, collatzStep^[i] n ≤ B

private lemma of_tail {n t : ℕ} (h : boundedAt (collatzStep^[t] n)) : boundedAt n := by
  obtain ⟨B, hb⟩ := h
  let f := fun i => collatzStep^[i] n
  refine ⟨max B ((Finset.range t).sup f), fun i => ?_⟩
  by_cases hi : i < t
  · exact le_max_of_le_right (Finset.le_sup (f := f) (Finset.mem_range.mpr hi))
  · have := hb (i-t)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
    exact le_max_of_le_left this

private lemma injective_orbit {n : ℕ} (bad : ¬ boundedAt n) :
    Function.Injective (fun i => collatzStep^[i] n) := by
  suffices sep : ∀ i j : ℕ, i < j → collatzStep^[i] n ≠ collatzStep^[j] n by
    intro i j h
    exact le_antisymm (le_of_not_gt (fun hlt => sep j i hlt h.symm))
      (le_of_not_gt (fun hlt => sep i j hlt h))
  intro i j hlt he
  have cyc : Function.IsPeriodicPt collatzStep (j-i) (collatzStep^[i] n) := by
    change collatzStep^[j-i] (collatzStep^[i] n) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, he]
  apply bad
  apply of_tail (t := i)
  let f := fun l => collatzStep^[l] (collatzStep^[i] n)
  refine ⟨(Finset.range (j-i)).sup f, fun k => ?_⟩
  rw [← cyc.iterate_mod_apply k]
  exact Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))

/-- Only injective orbits starting at their strict minimum must merge with
a smaller positive orbit. The two hitting times need not agree. -/
def Merge : Prop :=
  ∀ n : ℕ, 1048576 ≤ n → n % 4 = 3 → n % 3 ≠ 2 →
    Function.Injective (fun i => collatzStep^[i] n) →
    (∀ i : ℕ, 0 < i → n < collatzStep^[i] n) →
    ∃ x i j : ℕ, 0 < x ∧ x < n ∧ collatzStep^[i] n = collatzStep^[j] x

theorem bounded_iff : Bounded ↔ Merge := by
  classical
  constructor
  · intro hb n hn _ _ inj _
    obtain ⟨B, hB⟩ := hb n (by omega)
    let f : ℕ → Fin (B+1) := fun i => ⟨_, Nat.lt_succ_of_le (hB i)⟩
    obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact (ne (inj (congrArg Fin.val eq))).elim
  intro merge
  suffices ∀ n, 0 < n → boundedAt n from this
  by_contra! h
  let n := Nat.find h
  have spec : 0 < n ∧ ¬ boundedAt n := Nat.find_spec h
  have inj := injective_orbit spec.2
  have disjoint : ∀ x i j : ℕ, 0 < x → x < n → collatzStep^[i] n ≠ collatzStep^[j] x := by
    intro x i j hx lt eq
    have bx : boundedAt x := by
      by_contra bad
      exact (Nat.not_lt_of_le (Nat.find_min' h ⟨hx, bad⟩)) lt
    obtain ⟨B, hb⟩ := bx
    apply spec.2
    apply of_tail (t := i)
    rw [eq]
    exact ⟨B, fun k => by rw [← Function.iterate_add_apply]; exact hb _⟩
  have low : ∀ i : ℕ, n ≤ collatzStep^[i] n := by
    intro i
    have pos : 0 < collatzStep^[i] n := by
      induction i with
      | zero => exact spec.1
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        simp only [collatzStep, Nat.even_iff]
        split <;> omega
    exact le_of_not_gt (fun lt => disjoint _ i 0 pos lt rfl)
  have big : 1 < n := by
    by_contra! le
    have eq : collatzStep^[3] n = collatzStep^[0] n := by rw [show n = 1 by omega]; decide
    exact (by decide : (3 : ℕ) ≠ 0) (inj eq)
  have least : ∀ j, n ≤ halves^[j] n := by
    intro j
    obtain ⟨i, hi⟩ := reach n j
    rw [hi]
    exact low i
  have large : 1048576 ≤ n := by
    by_contra! lt
    obtain ⟨j, hj⟩ := descends halves (fun _ _ => rfl) n big lt
    exact (least j).not_gt hj
  have mod4 : n % 4 = 3 := by
    have a : n ≤ halves n := least 1
    have b : n ≤ halves (halves n) := least 2
    simp only [halves] at a b
    split_ifs at a b <;> omega
  have mod3 : n % 3 ≠ 2 := by
    intro h3
    let x := (2*n-1)/3
    have hx : 3*x+1 = 2*n := by unfold x; omega
    apply disjoint x 0 2 (by omega) (by omega)
    change n = collatzStep (collatzStep x)
    rw [show collatzStep x = 2*n by simp only [collatzStep, Nat.even_iff]; split <;> omega]
    simp [collatzStep]
  have strict : ∀ i : ℕ, 0 < i → n < collatzStep^[i] n := by
    intro i hi
    exact lt_of_le_of_ne (low i) (fun eq => hi.ne (show 0 = i from inj eq))
  obtain ⟨x, i, j, hx, lt, eq⟩ := merge n large mod4 mod3 inj strict
  exact disjoint x i j hx lt eq

theorem reduce_to_merge (merges : Merge) (cycles : Remaining) :
    type_of% @CollatzConjecture.collatz_conjecture :=
  reduce (bounded_iff.mpr merges) cycles

#print axioms bounded_iff
#print axioms reduce_to_merge

/-- The two residual statements are jointly equivalent to the original conjecture. -/
theorem characterization :
    (type_of% @CollatzConjecture.collatz_conjecture) ↔ Merge ∧ Remaining := by
  refine ⟨fun sol => ⟨bounded_iff.mp ?_, ?_⟩, fun h => reduce_to_merge h.1 h.2⟩
  · intro n hn
    obtain ⟨k, hk⟩ := sol n hn
    apply of_tail (t := k)
    rw [hk]
    have period : Function.IsPeriodicPt collatzStep 3 1 := by
      change collatzStep^[3] 1 = 1
      decide
    refine ⟨4, fun m => ?_⟩
    rw [← period.iterate_mod_apply m]
    have lt := Nat.mod_lt m (by decide : 0 < 3)
    generalize m % 3 = r at *
    interval_cases r <;> decide
  · intro S u v hu hv hk good pred
    have hs : S.Nonempty := Finset.card_pos.mp (by omega)
    have hm := (good _ (S.min'_mem hs)).1
    obtain ⟨j, hj⟩ := sol (S.min' hs).toNat (by omega)
    have stay := trapped S hs (fun y hy => ⟨by have := good y hy; omega, (good y hy).2⟩) pred j
    rw [hj] at stay
    omega

#print axioms characterization

end CollatzChain
