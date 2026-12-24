import Init
open Lean.Grind
namespace Elliptic
abbrev V (K : Type) := Fin 2 → K
variable {K : Type} [Field K]
abbrev Lin (K : Type) := V K → V K
def plus (x y : V K) : V K := fun i => x i + y i
def scale (a : K) (x : V K) : V K := fun i => a * x i
def zeroV : V K := fun _ => 0

structure Action (K : Type) [Field K] where
  mem : Lin K → V K → Prop
  prod : ∀ {A B x y}, mem A x → mem B y → mem (A ∘ B) (plus (A y) x)
  rightInv : ∀ {A x}, mem A x → ∃ B y, mem B y ∧ A ∘ B = id ∧ plus (A y) x = zeroV
  add : ∀ {A x}, mem A x → ∀ u v, A (plus u v) = plus (A u) (A v)
  hom : ∀ {A x}, mem A x → ∀ a v, A (scale a v) = scale a (A v)

variable (G : Action K)
def NoCommonFixedPoint : Prop := ¬ ∃ p, ∀ A x, G.mem A x → plus (A p) x = p

theorem difference {A : Lin K} {x y : V K} (hx : G.mem A x) (hy : G.mem A y) :
    G.mem id (fun i => x i - y i) := by
  obtain ⟨B,z,hB,h1,h2⟩ := G.rightInv hy
  have h := G.prod hx hB
  rw [h1] at h
  have eq : plus (A z) x = fun i => x i - y i := by
    funext i
    have hi := congrFun h2 i
    simp only [plus,zeroV] at *
    grind
  exact eq ▸ h

theorem translation (hf : NoCommonFixedPoint G) {a : K} {b : V K}
    (ha : a ≠ 1) (hs : G.mem (scale a) b) :
    ∃ v, G.mem id v ∧ v ≠ zeroV := by
  apply Classical.byContradiction
  intro bad
  apply hf
  let p : V K := fun i => b i / (1-a)
  have fix (v : V K) : plus (scale a v) b = v ↔ v = p := by
    constructor
    · intro eq
      funext i
      have hi := congrFun eq i
      simp only [plus,scale,p] at hi ⊢
      grind
    · rintro rfl
      funext i
      simp only [plus,scale,p]
      grind
  refine ⟨p, ?_⟩
  intro A x hx
  have h := G.prod hs hx
  have t := G.prod hx hs
  have comm : A ∘ scale a = scale a ∘ A := funext (G.hom hx a)
  rw [comm] at t
  have diff := difference G h t
  have eq : plus (scale a x) b = plus (A b) x := by
    funext i
    apply Classical.byContradiction
    intro ne
    apply bad
    refine ⟨_,diff,fun e => ne ?_⟩
    have hi := congrFun e i
    simp only [zeroV] at hi
    grind
  apply (fix _).mp
  have h1 := congrArg A ((fix p).mpr rfl)
  rw [G.add hx, G.hom hx] at h1
  funext i
  have u := congrFun h1 i
  have v := congrFun eq i
  simp only [plus,scale] at u v ⊢
  grind
def vec (x y : K) : V K := fun i => if i = 0 then x else y

def upper (a : K) : Lin K := fun v => (vec (v 0 + a * v 1) (v 1))
def lower (a : K) : Lin K := fun v => (vec (v 0) (v 1 + a * v 0))
def Lifts (A : Lin K) : Prop := ∃ x, G.mem A x

theorem conjugate {A : Lin K} (lift : Lifts G A) {x : V K} (hx : G.mem id x) :
    G.mem id (A x) := by
  obtain ⟨y,hy⟩ := lift
  have h := G.prod hy hx
  change G.mem A (plus (A x) y) at h
  have d := difference G h hy
  have e : (fun i => plus (A x) y i - y i) = A x := by
    funext i
    unfold plus
    grind
  rw [e] at d
  exact d

theorem both (hu : ∀ a, Lifts G (upper a)) (hl : ∀ a, Lifts G (lower a))
    {x : V K} (hx : G.mem id x) (nz : x ≠ zeroV) :
    ∀ w, G.mem id w := by
  have vert (v : V K) (hv : G.mem id v) (hn : v 0 ≠ 0) (c : K) :
      G.mem id (vec (0) (c)) := by
    have h := difference G (conjugate G (hl (c / v 0)) hv) hv
    refine Eq.mpr (congrArg (G.mem id) ?_) h
    funext i
    match i with
    | 0 => simp [lower,vec] <;> grind
    | 1 => simp [lower,vec] <;> grind
  have hor (v : V K) (hv : G.mem id v) (hn : v 1 ≠ 0) (c : K) :
      G.mem id (vec (c) (0)) := by
    have h := difference G (conjugate G (hu (c / v 1)) hv) hv
    refine Eq.mpr (congrArg (G.mem id) ?_) h
    funext i
    match i with
    | 0 => simp [upper,vec] <;> grind
    | 1 => simp [upper,vec] <;> grind
  have row : ∀ c : K, G.mem id (vec (c) (0)) := by
    by_cases h : x 0 = 0
    · apply hor x hx
      intro e
      apply nz
      funext i
      match i with
      | 0 => exact h
      | 1 => exact e
    · exact hor _ (vert x hx h 1) (Ne.symm Field.zero_ne_one)
  intro w
  have col := vert _ (row 1) (Ne.symm Field.zero_ne_one) (w 1)
  have t := G.prod (row (w 0)) col
  change G.mem id (plus (vec (0) (w 1)) (vec (w 0) (0))) at t
  have eq : plus (vec (0) (w 1)) (vec (w 0) (0)) = w := by
    funext i
    match i with
    | 0 => simp [plus,vec] <;> grind
    | 1 => simp [plus,vec] <;> grind
  rw [eq] at t
  exact t

theorem full (hu : ∀ a, Lifts G (upper a)) (hl : ∀ a, Lifts G (lower a))
    (hf : NoCommonFixedPoint G) {a : K} {b : V K} (ha : a ≠ 1) (hs : G.mem (scale a) b)
    {A : Lin K} (lift : Lifts G A) (w : V K) : G.mem A w := by
  obtain ⟨v,hv,hn⟩ := translation G hf ha hs
  obtain ⟨x,hx⟩ := lift
  have h := G.prod (both G hu hl hv hn (fun i => w i - x i)) hx
  change G.mem A (plus x (fun i => w i - x i)) at h
  have eq : plus x (fun i => w i - x i) = w := by
    funext i
    unfold plus
    grind
  rw [eq] at h
  exact h

def Many (p : K → Prop) := ∀ l : List K, ∃ t, t ∉ l ∧ p t

omit [Field K] in
theorem removeOne {p : K → Prop} (hp : Many p) (x : K) :
    Many (fun t => p t ∧ t ≠ x) := by
  intro l
  obtain ⟨t,hn,ht⟩ := hp (x::l)
  simp only [List.mem_cons] at hn
  exact ⟨t,fun h => hn (.inr h),ht,fun h => hn (.inl h)⟩

inductive Poly : Nat → (K → K) → Prop
  | const (c : K) : Poly 0 (fun _ => c)
  | next {n : Nat} {f : K → K} (c : K) (h : Poly n f) :
      Poly (n+1) (fun t => c + t * f t)

theorem quotient {n : Nat} {f : K → K} (h : Poly (n+1) f) (x : K) :
    ∃ g, Poly n g ∧ ∀ t, f t - f x = (t-x)*g t := by
  induction n generalizing f with
  | zero =>
    cases h with
    | next c h =>
      cases h with
      | const a => exact ⟨_, .const a, by intro t; grind⟩
  | succ n ih =>
    cases h with
    | @next _ q c hq =>
      obtain ⟨g,hg,eq⟩ := ih hq
      refine ⟨_, .next (q x) hg, ?_⟩
      intro t
      have := eq t
      grind

theorem identity {n : Nat} {f : K → K} (h : Poly n f)
    (roots : Many (fun t => f t = 0)) : ∀ t, f t = 0 := by
  induction n generalizing f with
  | zero =>
    cases h with
    | const a =>
      obtain ⟨_,_,ha⟩ := roots []
      exact fun _ => ha
  | succ n ih =>
    obtain ⟨x,_,hx⟩ := roots []
    obtain ⟨g,hg,eq⟩ := quotient h x
    have rg : Many (fun t => g t = 0) := by
      intro l
      obtain ⟨t,hn,ht,ne⟩ := removeOne roots x l
      refine ⟨t,hn,?_⟩
      have := eq t
      grind
    intro t
    have h0 := ih hg rg t
    have := eq t
    grind

def mat (a b c d : K) : Lin K :=
  fun v => vec (a*v 0+b*v 1) (c*v 0+d*v 1)

theorem regular (inf : Many (fun _ : K => True)) (a b c d : K) :
    Many (fun t => (a+t)*(d+t)-b*c ≠ 0) := by
  by_cases h : ∃ x, (a+x)*(d+x)-b*c = 0
  · obtain ⟨x,hx⟩ := h
    intro l
    obtain ⟨t,hn,⟨_,h1⟩,h2⟩ := removeOne (removeOne inf x) (-a-d-x) l
    refine ⟨t,hn,?_⟩
    intro ht
    have eq : (t-x)*(t-(-a-d-x)) = 0 := by grind
    grind
  · intro l
    obtain ⟨t,hn,_⟩ := inf l
    exact ⟨t,hn,fun e => h ⟨t,e⟩⟩

def Projects : Prop := ∀ a b c d : K, a*d-b*c ≠ 0 → Lifts G (mat a b c d)

theorem detects (inf : Many (fun _ : K => True)) (proj : Projects G)
    (hf : NoCommonFixedPoint G) (Q : K → K → K → K → V K → K)
    (poly : ∀ a b c d w, ∃ n, Poly n (fun t => Q (a+t) b c (d+t) w))
    (vanish : ∀ a b c d w, a*d-b*c ≠ 0 → G.mem (mat a b c d) w → Q a b c d w = 0) :
    ∀ a b c d w, Q a b c d w = 0 := by
  have hu : ∀ a, Lifts G (upper a) := by
    intro a
    have e : upper a = mat 1 a 0 1 := by
      funext v
      unfold upper mat
      congr 1 <;> grind
    rw [e]
    apply proj
    grind
  have hl : ∀ a, Lifts G (lower a) := by
    intro a
    have e : lower a = mat 1 0 a 1 := by
      funext v
      unfold lower mat
      congr 1 <;> grind
    rw [e]
    apply proj
    grind
  obtain ⟨s,_,⟨_,h0⟩,h1⟩ := removeOne (removeOne inf 0) 1 []
  have hs : Lifts G (scale s) := by
    have e : scale s = mat s 0 0 s := by
      funext v i
      match i with
      | 0 => simp [scale,mat,vec] <;> grind
      | 1 => simp [scale,mat,vec] <;> grind
    rw [e]
    apply proj
    grind
  obtain ⟨v,hv⟩ := hs
  intro a b c d w
  obtain ⟨n,hn⟩ := poly a b c d w
  have roots : Many (fun t => Q (a+t) b c (d+t) w = 0) := by
    intro l
    obtain ⟨t,ht,hd⟩ := regular inf a b c d l
    exact ⟨t,ht,vanish _ _ _ _ _ hd (full G hu hl hf h1 hv (proj _ _ _ _ hd) w)⟩
  have h := identity hn roots 0
  simpa only [Semiring.add_zero] using h

#print axioms Elliptic.detects
#print axioms Elliptic.full


abbrev Test (K : Type) [Field K] := K → K → K → K → V K → K

def Vanishes (Q : Test K) : Prop :=
  ∀ a b c d w, G.mem (mat a b c d) w → Q a b c d w = 0

def ClosureOf (raw : Action K) (tests : Test K → Prop) : Prop :=
  (∀ A x, raw.mem A x → G.mem A x) ∧
  ∀ a b c d w, a*d-b*c ≠ 0 →
    ((∀ Q, tests Q → Vanishes raw Q → Q a b c d w = 0) ↔ G.mem (mat a b c d) w)

def Separates (raw : Action K) (tests : Test K → Prop) : Prop :=
  ∀ Q, tests Q → Vanishes raw Q → ∀ a b c d w, Q a b c d w = 0

theorem raw_detects (raw : Action K) (tests : Test K → Prop)
    (inf : Many (fun _ : K => True)) (proj : Projects G)
    (closed : ClosureOf G raw tests) (hf : NoCommonFixedPoint raw)
    (poly : ∀ Q, tests Q → ∀ a b c d w, ∃ n, Poly n (fun t => Q (a+t) b c (d+t) w)) :
    Separates raw tests := by
  have free : NoCommonFixedPoint G := by
    rintro ⟨p,hp⟩
    exact hf ⟨p,fun A x hx => hp A x (closed.1 A x hx)⟩
  intro Q hQ van
  apply detects G inf proj free Q (poly Q hQ)
  intro a b c d w hd hm
  exact (closed.2 _ _ _ _ w hd).mpr hm Q hQ van

#print axioms Elliptic.raw_detects

def InPoly (f : K → K) := ∃ n, Poly n f

theorem polyAdd {f g : K → K} (hf : InPoly f) (hg : InPoly g) :
    InPoly (fun t => f t + g t) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  induction hn generalizing g m with
  | const a =>
    cases hm with
    | const b => exact ⟨_, .const _⟩
    | @next _ u b hu =>
      have e : (fun t => a + (b + t*u t)) = (fun t => (a+b)+t*u t) := by funext t; grind
      rw [e]
      exact ⟨_, .next _ hu⟩
  | @next _ u a hu ih =>
    cases hm with
    | const b =>
      have e : (fun t => (a+t*u t)+b) = (fun t => (a+b)+t*u t) := by funext t; grind
      rw [e]
      exact ⟨_, .next _ hu⟩
    | @next _ v b hv =>
      obtain ⟨_,hs⟩ := ih _ hv
      have e : (fun t => (a+t*u t)+(b+t*v t)) = (fun t => (a+b)+t*(u t+v t)) := by funext t; grind
      rw [e]
      exact ⟨_, .next _ hs⟩

theorem polyScale (a : K) {g : K → K} (hg : InPoly g) :
    InPoly (fun t => a * g t) := by
  obtain ⟨_,h⟩ := hg
  induction h with
  | const b => exact ⟨_, .const _⟩
  | @next _ u b hu ih =>
    obtain ⟨_,hs⟩ := ih
    have e : (fun t => a*(b+t*u t)) = (fun t => a*b+t*(a*u t)) := by funext t; grind
    rw [e]
    exact ⟨_, .next _ hs⟩

theorem polyMul {f g : K → K} (hf : InPoly f) (hg : InPoly g) :
    InPoly (fun t => f t * g t) := by
  obtain ⟨_,h⟩ := hf
  induction h with
  | const b => exact polyScale b hg
  | @next _ u b hu ih =>
    obtain ⟨_,hs⟩ := ih
    have e : (fun t => (b+t*u t)*g t) = (fun t => b*g t+(0+t*(u t*g t))) := by funext t; grind
    rw [e]
    exact polyAdd (polyScale b hg) ⟨_,.next 0 hs⟩

inductive Polynomial6 : Test K → Prop
  | const (k : K) : Polynomial6 (fun _ _ _ _ _ => k)
  | a : Polynomial6 (fun a _ _ _ _ => a)
  | b : Polynomial6 (fun _ b _ _ _ => b)
  | c : Polynomial6 (fun _ _ c _ _ => c)
  | d : Polynomial6 (fun _ _ _ d _ => d)
  | coord (i : Fin 2) : Polynomial6 (fun _ _ _ _ w => w i)
  | add {f g} : Polynomial6 f → Polynomial6 g →
      Polynomial6 (fun a b c d w => f a b c d w + g a b c d w)
  | mul {f g} : Polynomial6 f → Polynomial6 g →
      Polynomial6 (fun a b c d w => f a b c d w * g a b c d w)

theorem orbit (raw : Action K) (inf : Many (fun _ : K => True))
    (proj : Projects G) (closed : ClosureOf G raw Polynomial6) (hf : NoCommonFixedPoint raw) :
    Separates raw Polynomial6 := by
  apply raw_detects G raw Polynomial6 inf proj closed hf
  intro Q hQ a b c d w
  have shift (x : K) : InPoly (fun t => x+t) := by
    have e : (fun t : K => x+t) = (fun t => x+t*1) := by funext t; grind
    rw [e]
    exact ⟨_, .next x (.const 1)⟩
  change InPoly _
  induction hQ with
  | a => exact shift a
  | d => exact shift d
  | add _ _ ih jh => exact polyAdd ih jh
  | mul _ _ ih jh => exact polyMul ih jh
  | _ => exact ⟨_, .const _⟩

#print axioms Elliptic.orbit
end Elliptic
