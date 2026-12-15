import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1

-- Credit: @HrBDev
open OMA.S_oeis_a380494 OMA.T81Permutation OMA.A380494

namespace FirstTrigger380494

-- Independently generated initial values. See also @charlesbreeze's small-prime
-- calculation at https://github.com/lefttosolve2/open-math-agents/pull/237237
private def v (i : ℕ) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 14, 18, 20, 15, 21, 28, 11, 27, 30, 32, 36, 40, 25, 48, 13, 35, 45, 50, 42, 49, 56, 60, 63, 70, 64, 22, 55, 33, 77, 75, 26, 54, 80, 72, 90, 100, 34, 88, 17, 81, 110, 39, 52, 96, 112, 65, 84, 78, 128, 108, 120, 44, 99][i]?.getD 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem cert : ∀ i : Fin 65,
    let d := (Nat.digits 10 (v i.val)).sum + 1
    let y := v (i.val+1)
    0 < y ∧ d ∣ y ∧ (∀ j : Fin (i.val+1), v j.val ≠ y) ∧
    (∀ m : Fin y, 0 < m.val → d ∣ m.val → ∃ j : Fin (i.val+1), v j.val = m.val) := by
  decide +kernel

private theorem initialValues (i : ℕ) (hi : i < 66) : a (i+1) = v i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact x0
    | succ k =>
      obtain ⟨pos, dvd, fresh, minimal⟩ := cert ⟨k, by omega⟩
      have prev : ∀ j ≤ k, a (j+1) = v j := fun j hj => ih j (by omega) (by omega)
      have st := step k
      dsimp only at st pos dvd fresh minimal
      rw [prev k le_rfl] at st
      apply le_antisymm
      · apply greedyLe (k := k)
        rw [prev k le_rfl]
        exact ⟨pos, fun j hj => by rw [prev j hj]; exact fresh ⟨j, by omega⟩, dvd⟩
      · by_contra! lt
        obtain ⟨j, hj⟩ := minimal ⟨_, lt⟩ st.1 st.2.2
        exact st.2.1 j.val (by omega) ((prev j.val (by omega)).trans hj)

private theorem small : ∀ i : Fin 66, (Nat.digits 10 (v i.val)).sum + 1 ≤ 19 := by
  decide +kernel

theorem firstPrime (p i : ℕ) (hp : 19 < p) (prime : p.Prime)
    (hit : (Nat.digits 10 (a (i+1))).sum + 1 = p)
    (first : ∀ j < i, (Nat.digits 10 (a (j+1))).sum + 1 ≠ p) :
    66 ≤ i ∧ a (i+1+1) = p := by
  constructor
  · by_contra! lt
    rw [initialValues i lt] at hit
    exact hp.not_ge (hit ▸ (show (Nat.digits 10 (v i)).sum + 1 ≤ 19 from small ⟨i, lt⟩))
  have unused : ∀ j ≤ i, a (j+1) ≠ p := by
    intro j hj eq
    cases j with
    | zero =>
      have h : p = 1 := eq.symm.trans x0
      omega
    | succ k =>
      have pr : (a (k+1+1)).Prime := eq.symm ▸ prime
      exact first k (by omega) ((driver_of_prime pr).trans eq)
  have dv : p ∣ a (i+1+1) := hit ▸ (step i).2.2
  exact le_antisymm (greedyLe (k := i) (m := p) ⟨prime.pos, unused, by rw [hit]⟩)
    (Nat.le_of_dvd (xpos (i+1)) dv)

end FirstTrigger380494

theorem OMA.solution : OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro p i hp _ prime
  exact FirstTrigger380494.firstPrime p i hp prime

