import Init
namespace PeriodRank

def B : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | k+1, n+1 => B (k+1) n + B k (n+1)

theorem stepB (k n : Nat) : B (k+1) (n+1) = B (k+1) n + B k (n+1) := by rw [B]

theorem monoN (k : Nat) {a b : Nat} (h : a ≤ b) : B k a ≤ B k b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    cases k with
    | zero => simp [B]
    | succ k => rw [stepB]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem bzero (k : Nat) : B k 0 = 1 := by cases k <;> simp [B]

theorem monoK (n : Nat) {a b : Nat} (h : a ≤ b) : B a n ≤ B b n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    cases n with
    | zero => simp only [bzero, Nat.le_refl]
    | succ n => rw [stepB]; exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem block (k n m : Nat) :
    B (k+1) (n+m) ≤ B (k+1) n + m * B k (n+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, stepB k (n+m), Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add (Nat.le_trans ih (Nat.add_le_add_left
      (Nat.mul_le_mul_left m (monoN k (Nat.le_succ _))) _)) (Nat.le_refl _)

theorem scale (k L d : Nat) (pos : 0 < L) :
    B k (L*d) ≤ L^k * B k d := by
  induction k generalizing d with
  | zero => simp [B]
  | succ k ih =>
    induction d with
    | zero => simp [B]; exact Nat.pow_pos pos
    | succ d hd =>
      rw [Nat.mul_succ, stepB k d, Nat.mul_add]
      apply Nat.le_trans (block k (L*d) L)
      apply Nat.add_le_add hd
      rw [← Nat.mul_succ, Nat.pow_succ, Nat.mul_comm (L^k), Nat.mul_assoc]
      exact Nat.mul_le_mul_left L (ih _)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem lower (r q : Nat) (f : Nat → Nat) (n : Nat) (jets : ∀ i, i < n → q ≤ f i + B r i) : n*q ≤ total f n + B (r+1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, total, stepB, Nat.add_add_add_comm]
    exact Nat.add_le_add (ih (fun i hi => jets i (Nat.lt_succ_of_lt hi))) (Nat.le_trans (jets n (Nat.lt_succ_self n))
      (Nat.add_le_add_left (monoN r (Nat.le_succ n)) _))

theorem dimension (r k C : Nat)
    (bounds : ∀ d n : Nat, 0 < d → 0 < n → ∃ f : Nat → Nat,
      (∀ i, i < n → B k d ≤ f i + B r i) ∧
      total f n ≤ C*d*B k d) : k ≤ r := by
  apply Nat.le_of_not_gt
  intro hr
  let L := C+1
  let d := L^k+1
  let n := L*d
  have hp : 0 < L := Nat.succ_pos _
  obtain ⟨f, jets, h⟩ := bounds d n (Nat.succ_pos _) (Nat.mul_pos hp (Nat.succ_pos _))
  have lo := lower r (B k d) f n jets
  have hi := Nat.le_trans (monoK n hr) (scale k L d hp)
  have fin := Nat.le_trans lo (Nat.add_le_add h hi)
  rw [← Nat.add_mul] at fin
  have hq : 0 < B k d := by
    have t := monoN k (Nat.zero_le d)
    rw [bzero] at t
    exact t
  have lt : C*d+L^k < n := by
    change C*d+L^k < (C+1)*d
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt hq) fin

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | m+1, j+1 => choose m j + choose m (j+1)

theorem above (m j : Nat) (h : m < j) : choose m j = 0 := by
  induction m generalizing j with
  | zero => cases j with
    | zero => exact False.elim (Nat.lt_irrefl _ h)
    | succ j => rw [choose]
  | succ m ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ j =>
      have t := Nat.lt_of_succ_lt_succ h
      rw [choose, ih j t, ih (j+1) (Nat.lt_succ_of_lt t), Nat.add_zero]

theorem diagonal (k : Nat) : choose k k = 1 := by
  induction k with
  | zero => rw [choose]
  | succ k ih => rw [choose, ih, above k (k+1) (Nat.lt_succ_self _), Nat.add_zero]

theorem count (k n : Nat) : B k n = choose (n+k) k := by
  induction k generalizing n with
  | zero => rw [B, choose]
  | succ k ih =>
    induction n with
    | zero => rw [bzero, Nat.zero_add, diagonal]
    | succ n hn =>
      rw [stepB, hn, ih, Nat.succ_add n k, Nat.add_succ n k, Nat.succ_add n (k+1), Nat.add_succ n k, Nat.add_comm (choose _ _)]
      conv => rhs; rw [choose]

theorem six (r C : Nat)
    (estimates : ∀ d n : Nat, 0 < d → 0 < n → ∃ kernel image : Nat → Nat,
      (∀ i, i < n → kernel i + image i = choose (d+6) 6 ∧
        image i ≤ choose (i+r) r) ∧
      total kernel n ≤ C*d*choose (d+6) 6) : 6 ≤ r := by
  apply dimension r 6 C
  intro d n hd hn
  obtain ⟨f,g,h,mean⟩ := estimates d n hd hn
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    obtain ⟨eq,le⟩ := h i hi
    rw [count, count, ← eq]
    exact Nat.add_le_add_left le _
  · rw [count]
    exact mean

#print axioms PeriodRank.six
#print axioms PeriodRank.dimension
end PeriodRank
