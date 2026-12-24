import Init
namespace Newton
abbrev Index := Fin 6 → Nat

def fac : Nat → Nat
  | 0 => 1
  | n+1 => fac n * (n+1)

def fall (h x : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => fall h x n * (x - h*n)

theorem vanish (h x n : Nat) (lt : x < n) : fall h (h*x) n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fall]
    by_cases e : x = n
    · rw [e, Nat.sub_self, Nat.mul_zero]
    · rw [ih (by omega), Nat.zero_mul]

theorem self (h x : Nat) : fall h (h*x) x = h^x * fac x := by
  induction x with
  | zero => simp [fall,fac]
  | succ x ih =>
    have aux (n : Nat) (le : n ≤ x) :
        fall h (h*(x+1)) (n+1) = (h*(x+1)) * fall h (h*x) n := by
      induction n with
      | zero => simp [fall]
      | succ n hn =>
        rw [fall, hn (by omega)]
        conv => rhs; rhs; rw [fall]
        rw [Nat.mul_succ h x, Nat.mul_succ h n, Nat.add_sub_add_right, Nat.mul_assoc]
    rw [aux x (Nat.le_refl _), ih, fac, Nat.pow_succ]
    ac_rfl

def deg (x : Index) := x 0 + x 1 + x 2 + x 3 + x 4 + x 5
def prod (f : Index) := f 0 * f 1 * f 2 * f 3 * f 4 * f 5

def entry (m : Nat) (x y : Index) :=
  prod (fun i => fall (2^m) (2^m * x i) (y i))

theorem triangular (m : Nat) (x y : Index) (le : deg x ≤ deg y)
    (ne : x ≠ y) : entry m x y = 0 := by
  have ex : ∃ i, x i < y i := by
    apply Classical.byContradiction
    intro bad
    have h (i) : y i ≤ x i := Nat.le_of_not_gt (fun e => bad ⟨i,e⟩)
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    unfold deg at le
    apply ne
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => omega
  obtain ⟨i,hi⟩ := ex
  unfold entry prod
  have e := vanish (2^m) _ _ hi
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [e]

theorem diagonal (m : Nat) (x : Index) :
    entry m x x = 2^(m*deg x) * prod (fun i => fac (x i)) := by
  simp only [entry, prod, self, deg, Nat.mul_add, Nat.pow_add, Nat.pow_mul]
  ac_rfl

def expand (f : Index → Int) (minor : List Index → Int)
    (before : List Index) : List Index → Int
  | [] => 0
  | y::ys => f y * minor (before ++ ys) - expand f minor (before ++ [y]) ys

def det (m : Nat) : List Index → List Index → Int
  | [], _ => 1
  | x::xs, cols => expand (fun y => Int.ofNat (entry m x y)) (det m xs) [] cols

theorem blank (f : Index → Int) (minor : List Index → Int)
    (ys pre : List Index) (hz : ∀ y ∈ ys, f y = 0) :
    expand f minor pre ys = 0 := by
  induction ys generalizing pre with
  | nil => rfl
  | cons y ys ih =>
    rw [expand, hz y (by simp), ih _ (fun z h => hz z (by simp [h]))]
    simp

def ordered : List Index → Prop
  | [] => True
  | x::xs => (∀ y ∈ xs, deg x ≤ deg y ∧ x ≠ y) ∧ ordered xs

def weight : List Index → Nat
  | [] => 0
  | x::xs => deg x + weight xs

def factor : List Index → Nat
  | [] => 1
  | x::xs => prod (fun i => fac (x i)) * factor xs

theorem determinant (m : Nat) (xs : List Index) (h : ordered xs) :
    det m xs xs = Int.ofNat (2^(m*weight xs) * factor xs) := by
  induction xs with
  | nil => simp [det,weight,factor]
  | cons x xs ih =>
    rw [ordered] at h
    rw [det, expand, blank _ _ xs _ (by
      intro y hy
      rw [triangular m x y (h.1 y hy).1 (h.1 y hy).2]
      rfl)]
    simp only [Int.sub_zero, List.nil_append, ih h.2, diagonal,weight,factor,
      Nat.mul_add, Nat.pow_add, ← show ∀ a b : Nat, Int.ofNat (a*b) = Int.ofNat a * Int.ofNat b from fun _ _ => rfl]
    congr 1
    ac_rfl

theorem factorPos (xs : List Index) : 0 < factor xs := by
  have fp (n : Nat) : 0 < fac n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    apply Nat.mul_pos _ ih
    unfold prod
    repeat first | apply Nat.mul_pos | apply fp

def subpower (u : Nat → Nat) : Prop :=
  ∀ p : Nat, ∃ N : Nat, ∀ k ≥ N, (u k)^p ≤ k

theorem growth {u : Nat → Nat} (hu : subpower u) (a b : Nat) :
    subpower (fun k => (u k)^a * b) := by
  intro p
  obtain ⟨N,H⟩ := hu (a*p*2)
  refine ⟨N + b^(p*2), ?_⟩
  intro k hk
  have ha := H k (by omega)
  have hb : b^(p*2) ≤ k := by omega
  have h := Nat.mul_le_mul ha hb
  rw [Nat.mul_assoc a p 2, Nat.pow_mul (u k) a, ← Nat.mul_pow, Nat.pow_mul,
    Nat.pow_two] at h
  exact Nat.le_of_not_gt (fun lt => Nat.not_le_of_gt (Nat.mul_self_lt_mul_self lt) h)

theorem grid_bound (xs : List Index) (ho : ordered xs) (m : Nat → Nat)
    (hs : subpower (fun k => 2^(m k))) :
    (∀ k, 0 < det (m k) xs xs) ∧ subpower (fun k => (det (m k) xs xs).toNat) := by
  constructor
  · intro k
    rw [determinant _ _ ho]
    have hp : 0 < 2^(m k * weight xs) * factor xs := Nat.mul_pos (Nat.pow_pos (by decide)) (factorPos xs)
    change (0 : Int) < ((2^(m k * weight xs) * factor xs : Nat) : Int)
    omega
  · simp only [determinant _ _ ho,  Nat.pow_mul]
    exact growth hs (weight xs) (factor xs)

#print axioms Newton.grid_bound
theorem smaller {u v : Nat → Nat} (hu : subpower u)
    (h : ∀ k, v k ≤ u k) : subpower v := by
  intro p
  obtain ⟨N,H⟩ := hu p
  exact ⟨N, fun k hk => Nat.le_trans (Nat.pow_le_pow_left (h k) p) (H k hk)⟩

theorem lattice_bound (xs : List Index) (ho : ordered xs)
    (I s J : Nat → Nat) (hI : subpower I)
    (depth : ∀ k, 2^(s k) ≤ I k)
    (index : ∀ k, J k ∣ (det (2+s k) xs xs).toNat) : subpower J := by
  have hm : subpower (fun k => 2^(2+s k)) := by
    apply smaller (growth hI 1 4)
    intro k
    rw [Nat.pow_one, Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_right 4 (depth k)
  obtain ⟨pos, small⟩ := grid_bound xs ho _ hm
  apply smaller small
  intro k
  apply Nat.le_of_dvd _ (index k)
  have h := pos k
  change 0 < (det (2+s k) xs xs).toNat
  omega

#print axioms Newton.lattice_bound
end Newton
