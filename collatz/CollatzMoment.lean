import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

/-! A finite geometric estimate for the 4/5 case of Korec's density theorem. -/


-- Credit: @HrBDev

open CollatzConjecture Finset
namespace CollatzMoment

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => odds k x + T^[k] x % 2

lemma cap (k x : ℕ) : odds k x ≤ k := by
  induction k with
  | zero => simp [odds]
  | succ k ih => rw [odds]; omega

lemma lift (k x a : ℕ) :
    T^[k] (x + 2^k*a) = T^[k] x + 3^(odds k x)*a ∧
    odds k (x + 2^k*a) = odds k x := by
  induction k generalizing a with
  | zero => simp [odds]
  | succ k ih =>
    rw [pow_succ, mul_assoc, odds, odds, Function.iterate_succ_apply',
      Function.iterate_succ_apply', (ih (2*a)).1, (ih (2*a)).2]
    have he : (T^[k] x + 3^odds k x * (2*a)) % 2 = T^[k] x % 2 := by
      rw [← mul_assoc, mul_right_comm]; omega
    rw [he, pow_add]
    refine ⟨?_, rfl⟩
    generalize T^[k] x = y at *
    rw [T, T, he]
    split <;> rename_i h
    · rw [h, pow_zero, mul_one]
      ring_nf
      omega
    · rw [show y % 2 = 1 by omega]
      ring_nf
      omega

def wt (a b k x : ℕ) := a ^ odds k x * b ^ (k - odds k x)

lemma wt_step (a b k x : ℕ) : wt a b (k+1) x =
    wt a b k x * (if T^[k] x % 2 = 0 then b else a) := by
  unfold wt
  rw [odds]
  split <;> rename_i h
  · have := cap k x
    rw [h, add_zero, show k+1-odds k x = k-odds k x+1 by omega, pow_succ, mul_assoc]
  · rw [show T^[k] x % 2 = 1 by omega, pow_succ, Nat.add_sub_add_right]
    ring

lemma moment (a b k : ℕ) :
    ∑ x ∈ range (2^k), wt a b k x = (a+b)^k := by
  induction k with
  | zero => simp [wt, odds]
  | succ k ih =>
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, pow_succ, ← ih, sum_mul]
    apply sum_congr rfl
    intro x _
    have h := lift k x 1
    simp only [mul_one] at h
    rw [wt_step, wt_step, add_comm (2^k) x, h.1, wt, wt, h.2]
    have ho : 3 ^ odds k x % 2 = 1 := by
      exact Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
    split_ifs <;> first | omega | ring

lemma height (k x : ℕ) :
    2^k * T^[k] x + 1 ≤ 3^odds k x * (x + 2^k) := by
  induction k with
  | zero => simp [odds]
  | succ k ih =>
    have hp : 1 ≤ 3 ^ odds k x := Nat.one_le_pow _ _ (by decide)
    rw [Function.iterate_succ_apply', odds, pow_succ]
    generalize T^[k] x = y at *
    rw [T]
    split <;> rename_i h
    · rw [h, add_zero]
      rw [mul_assoc, show 2 * (y / 2) = y by omega]
      exact ih.trans (by gcongr; omega)
    · rw [show y % 2 = 1 by omega, pow_succ, mul_assoc, show 2 * ((3*y+1)/2) = 3*y+1 by omega]
      have hex : 2^k ≤ 2^k * 3^odds k x := Nat.le_mul_of_pos_right _ hp
      linarith [show 0 ≤ 2^k * 3^odds k x by positivity]

lemma small (k x : ℕ) (hx : x < 2^k) : T^[k] x < 2 * 3^odds k x := by
  apply (mul_lt_mul_iff_right₀ (show 0 < 2^k by positivity)).mp
  calc
    _ < 3^odds k x * (x + 2^k) := height k x
    _ ≤ 3^odds k x * (2^k + 2^k) := by gcongr
    _ = _ := by ring

lemma tail_bound (a b k j : ℕ) (h : b ≤ a) :
    ((range (2^k)).filter (fun x => j ≤ odds k x)).card * (a^j * b^(k-j)) ≤ (a+b)^k := by
  rw [← moment]
  let S := (range (2^k)).filter (fun x => j ≤ odds k x)
  calc
    _ = ∑ _x ∈ S, a^j * b^(k-j) := by simp [S]
    _ ≤ ∑ x ∈ S, wt a b k x := by
      apply sum_le_sum
      intro x hx
      have le := (mem_filter.mp hx).2
      have c := cap k x
      unfold wt
      calc
        _ = a^j * b^(odds k x - j) * b^(k - odds k x) := by
          rw [mul_assoc, ← pow_add, show odds k x - j + (k - odds k x) = k-j by omega]
        _ ≤ a^j * a^(odds k x - j) * b^(k - odds k x) := by gcongr
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le le]
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

lemma ordinary (n : ℕ) : ∀ j, ∃ i, T^[j] n = collatzStep^[i] n := by
    intro j
    induction j with
    | zero => exact ⟨0, rfl⟩
    | succ j ih =>
      obtain ⟨i, hi⟩ := ih
      rw [Function.iterate_succ_apply', hi]
      generalize hx : collatzStep^[i] n = x
      by_cases ev : Even x
      · refine ⟨i+1, ?_⟩
        rw [Function.iterate_succ_apply', hx, collatzStep, if_pos ev, T, if_pos (Nat.even_iff.mp ev)]
      · have ev' : Even (3*x+1) := by rw [Nat.even_iff] at ev ⊢; omega
        refine ⟨i+1+1, ?_⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx,
          show collatzStep x = 3*x+1 by rw [collatzStep, if_neg ev], collatzStep, if_pos ev',
          T, if_neg (mt Nat.even_iff.mpr ev)]


lemma geometric (m : ℕ) :
    1001^m * ((range (2^(400*m))).filter (fun x => x^4 ≤ (T^[400*m] x)^5)).card ≤
      5 * (1000 * 2^400)^m := by
  let A := (range (2^(400*m))).filter (fun x => 201*m ≤ odds (400*m) x)
  have tail : 1001^m * A.card ≤ (1000 * 2^400)^m := by
    have h := tail_bound 101 100 (400*m) (201*m) (by decide)
    change A.card * _ ≤ 201^(400*m) at h
    rw [show 400*m-201*m = 199*m by omega, pow_mul, pow_mul, ← mul_pow, pow_mul] at h
    have c : 1001 * 201^400 ≤ (1000 * 2^400) * (101^201 * 100^199) := by decide +kernel
    apply (mul_le_mul_iff_left₀ (show 0 < (101^201 * 100^199)^m by positivity)).mp
    rw [mul_assoc, ← mul_pow (1000 * 2^400)]
    apply le_trans (Nat.mul_le_mul_left _ h)
    rw [← mul_pow]
    exact Nat.pow_le_pow_left c _
  have cover : (range (2^(400*m))).filter (fun x => x^4 ≤ (T^[400*m] x)^5) ⊆
      range (4 * (2^399)^m) ∪ A := by
    intro x hx
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    by_cases p : 201*m ≤ odds (400*m) x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,p⟩)
    apply mem_union_left
    rw [mem_range]
    apply (pow_lt_pow_iff_left₀ (by omega) (by positivity) (by decide : 4 ≠ 0)).mp
    have lt := small _ _ (mem_range.mp hx)
    have le : T^[400*m] x < 2 * (3^201)^m := by
      rw [← pow_mul]
      exact lt.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    apply (h.trans_lt (Nat.pow_lt_pow_left le (by decide : 5 ≠ 0))).trans_le
    rw [mul_pow, mul_pow, ← pow_mul (3^201), ← pow_mul (2^399), Nat.mul_comm m 5,
      Nat.mul_comm m 4, pow_mul (3^201), pow_mul (2^399)]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide +kernel) m)
  have c := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at c
  have lo : 1001^m * (2^399)^m ≤ (1000 * 2^400)^m := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have h := Nat.mul_le_mul_left (1001^m) c
  rw [mul_add, ← mul_assoc, mul_comm _ 4, mul_assoc] at h
  omega


lemma visits (x N m : ℕ) (hinj : Function.Injective (fun i : ℕ => T^[i] x)) :
    ((range N).filter (fun i => T^[i] x < 32^m)).card ≤ 3 * 29^m := by
  let I := (range N).filter (fun i => T^[i] x < 32^m)
  let P := fun i : ℕ => 3*m ≤ odds (5*m) (T^[i] x)
  let A := (range (2^(5*m))).filter (fun y => 3*m ≤ odds (5*m) y)
  have tail : A.card ≤ 29^m := by
    have h := tail_bound 3 2 (5*m) (3*m) (by decide)
    change A.card * _ ≤ _ at h
    rw [show 5*m-3*m = 2*m by omega, pow_mul, pow_mul, ← mul_pow, pow_mul] at h
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < ((3:ℕ)^3 * 2^2)^m)).mp
    rw [← mul_pow]
    exact h.trans (Nat.pow_le_pow_left (by decide) m)
  have high : (I.filter P).card ≤ A.card := by
    apply card_le_card_of_injOn (fun i => T^[i] x) _ hinj.injOn
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [pow_mul]; exact (mem_filter.mp hi).2), hp⟩
  have low : (I.filter (fun i => ¬ P i)).card ≤ (range (2*29^m)).card := by
    apply card_le_card_of_injOn (fun i => T^[5*m+i] x)
    · intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      have h := small (5*m) (T^[i] x) (by rw [pow_mul]; exact (mem_filter.mp hi).2)
      change T^[5*m+i] x ∈ range (2*29^m)
      rw [Function.iterate_add_apply, mem_range]
      apply h.trans_le
      apply Nat.mul_le_mul_left
      have hle : odds (5*m) (T^[i] x) ≤ 3*m := Nat.le_of_lt (Nat.lt_of_not_ge hp)
      exact (Nat.pow_le_pow_right (by decide : 0 < 3) hle).trans
        (by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _)
    · intro i _ j _ he
      exact Nat.add_left_cancel (hinj he)
  rw [card_range] at low
  have h := card_filter_add_card_filter_not (s := I) P
  change I.card ≤ _
  omega

lemma reciprocal (x N m : ℕ) (hinj : Function.Injective (fun i : ℕ => T^[i] x))
    (hmin : ∀ i < N, 32^m ≤ T^[i] x) :
    ∑ i ∈ range N, 1 / (T^[i] x : ℝ) ≤ 928 * (29/32 : ℝ)^m := by
  let I := fun j : ℕ => (range N).filter (fun i => T^[i] x < 32^j)
  let f := fun i : ℕ => 1 / (T^[i] x : ℝ)
  have aux (j : ℕ) (hj : m ≤ j) :
      ∑ i ∈ I j, f i + 928 * (29/32 : ℝ)^j ≤ 928 * (29/32 : ℝ)^m := by
    induction j, hj using Nat.le_induction with
    | base =>
      have hem : I m = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,lt⟩ := mem_filter.mp hi
        exact lt.not_ge (hmin i (mem_range.mp hi))
      simp [hem]
    | succ j _ ih =>
      have sub : I j ⊆ I (j+1) := fun i hi => by
        obtain ⟨hi,lt⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi, lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
      have shell : ∑ i ∈ I (j+1) \ I j, f i ≤ 87 * (29/32 : ℝ)^j := by
        calc
          _ ≤ ∑ _i ∈ I (j+1) \ I j, 1 / (32:ℝ)^j := by
            apply sum_le_sum
            intro i hi
            obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
            have le : 32^j ≤ T^[i] x := le_of_not_gt fun h =>
              hn (mem_filter.mpr ⟨(mem_filter.mp hi).1,h⟩)
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)
          _ = ((I (j+1) \ I j).card : ℝ) * (1 / 32^j) := by simp
          _ ≤ (3 * (29:ℝ)^(j+1)) * (1 / 32^j) := by
            gcongr
            exact_mod_cast (card_le_card sdiff_subset).trans (visits x N (j+1) hinj)
          _ = _ := by rw [div_pow, pow_succ]; ring
      rw [← sum_sdiff sub, pow_succ]
      linarith
  let z := (range N).sup (fun i => T^[i] x)
  let j := Nat.log 32 z + 1
  have hj : z < 32^j := Nat.lt_pow_succ_log_self (by decide) z
  have he : I (m+j) = range N := by
    apply filter_true_of_mem
    intro i hi
    exact (le_sup (f := fun i => T^[i] x) hi).trans_lt
      (hj.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have h := aux (m+j) (by omega)
  rw [he] at h
  exact (le_add_of_nonneg_right (by positivity)).trans h
lemma rate (m : ℕ) : m * 1000^m ≤ 1000 * 1001^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.pow_le_pow_left (show 1000 ≤ 1001 by decide) m
    rw [pow_succ, pow_succ]
    linarith

end CollatzMoment

open CollatzMoment

open CollatzConjecture Classical in
theorem density : ∀ d : ℕ, 0 < d → ∃ M : ℕ, ∀ Z : ℕ, M ≤ Z →
    d * ((Finset.range Z).filter (fun u =>
      100000 ≤ u ∧ (u % 6 = 1 ∨ u % 6 = 5) ∧
      ∀ i : ℕ, u ^ 4 ≤ (collatzStep^[i] u) ^ 5)).card ≤ Z := by
  classical
  intro d _
  let b : ℕ := 2^400
  have hb : 1 < b := by decide +kernel
  refine ⟨b^(5000*d*b), ?_⟩
  intro Z hZ
  let m := Nat.log b Z + 1
  have hz : Z ≠ 0 := ne_of_gt (lt_of_lt_of_le (pow_pos (by omega : 0 < b) _) hZ)
  have up : Z < 2^(400*m) := by rw [pow_mul]; exact Nat.lt_pow_succ_log_self hb Z
  have lo : b^m ≤ Z*b := by
    unfold m
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self b hz)
  have size : 5000*d*b ≤ m := Nat.le.step (Nat.le_log_of_pow_le hb hZ)
  have bound : d * (5*b) * 1000^m ≤ 1001^m := by
    apply (mul_le_mul_iff_right₀ (by decide : 0 < (1000 : ℕ))).mp
    calc
      _ = 5000*d*b * 1000^m := by rw [show 5000 = 1000 * 5 by decide]; ac_rfl
      _ ≤ m * 1000^m := Nat.mul_le_mul_right _ size
      _ ≤ _ := rate m
  apply le_trans (Nat.mul_le_mul_left d (card_le_card
    (t := (range (2^(400*m))).filter (fun x => x^4 ≤ (T^[400*m] x)^5)) ?_))
  · apply (mul_le_mul_iff_right₀ (by positivity : 0 < (1001:ℕ)^m)).mp
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left d (geometric m)).trans
    rw [mul_pow]
    change d * (5 * (1000^m * b^m)) ≤ _
    calc
      _ ≤ d * (5 * (1000^m * (Z*b))) := by gcongr
      _ = d * (5*b) * 1000^m * Z := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ bound
  · intro x hx
    obtain ⟨hx, _, _, hh⟩ := mem_filter.mp hx
    obtain ⟨i, hi⟩ := ordinary x (400*m)
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hx).trans up), by rw [hi]; exact hh i⟩

#print axioms density
#print axioms CollatzMoment.visits
#print axioms CollatzMoment.reciprocal
