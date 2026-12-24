import EllipticOrbit
open Lean.Grind
namespace Elliptic
variable {K : Type} [Field K] (G : Action K)

def DenseLinear : Prop := ∀ Q : Test K, Polynomial6 Q →
  (∀ a b c d, Lifts G (mat a b c d) → Q a b c d zeroV = 0) →
  ∀ a b c d, Q a b c d zeroV = 0

theorem substitute {Q : Test K} (h : Polynomial6 Q)
    (a b c d : Test K) (w : Fin 2 → Test K)
    (ha : Polynomial6 a) (hb : Polynomial6 b) (hc : Polynomial6 c)
    (hd : Polynomial6 d) (hw : ∀ i, Polynomial6 (w i)) :
    Polynomial6 (fun x y z t v => Q (a x y z t v) (b x y z t v)
      (c x y z t v) (d x y z t v) (fun i => w i x y z t v)) := by
  induction h with
  | const k => exact .const k
  | a => exact ha
  | b => exact hb
  | c => exact hc
  | d => exact hd
  | coord i => exact hw i
  | add _ _ p q => exact .add p q
  | mul _ _ p q => exact .mul p q

theorem onto {v : V K} (hn : v ≠ zeroV) (u : V K) :
    ∃ a b c d, mat a b c d v = u := by
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro he
      apply hn
      funext i
      match i with
      | 0 => exact h
      | 1 => exact he
    refine ⟨0,u 0/v 1,0,u 1/v 1,?_⟩
    funext i
    match i with
    | 0 => simp [mat,vec] <;> grind
    | 1 => simp [mat,vec] <;> grind
  · refine ⟨u 0/v 0,0,u 1/v 0,0,?_⟩
    funext i
    match i with
    | 0 => simp [mat,vec] <;> grind
    | 1 => simp [mat,vec] <;> grind

theorem direct (dense : DenseLinear G) {v : V K} (hv : G.mem id v)
    (hn : v ≠ zeroV) : Separates G Polynomial6 := by
  intro Q hQ van a b c d w
  have outer : Polynomial6 (fun x y z t (_ : V K) => Q x y z t w) :=
    substitute hQ _ _ _ _ (fun i _ _ _ _ _ => w i)
      .a .b .c .d (fun i => .const _)
  apply dense _ outer _ a b c d
  intro A B C D lift
  obtain ⟨p,hp⟩ := lift
  let R : Test K := fun x y z t _ => Q A B C D (plus p (mat x y z t v))
  have hR : Polynomial6 R := by
    apply substitute hQ (fun _ _ _ _ _ => A) (fun _ _ _ _ _ => B)
      (fun _ _ _ _ _ => C) (fun _ _ _ _ _ => D)
      (fun i x y z t _ => plus p (mat x y z t v) i)
      (.const _) (.const _) (.const _) (.const _)
    intro i
    match i with
    | 0 => exact .add (.const _) (.add (.mul .a (.const _)) (.mul .b (.const _)))
    | 1 => exact .add (.const _) (.add (.mul .c (.const _)) (.mul .d (.const _)))
  have hvan : ∀ x y z t, Lifts G (mat x y z t) → R x y z t zeroV = 0 := by
    intro x y z t hl
    exact van A B C D _ (G.prod (conjugate G hl hv) hp)
  obtain ⟨x,y,z,t,eq⟩ := onto hn (fun i => w i - p i)
  have hh := dense R hR hvan x y z t
  unfold R at hh
  rw [eq] at hh
  have he : plus p (fun i => w i - p i) = w := by
    funext i
    unfold plus
    grind
  rw [he] at hh
  exact hh
#print axioms Elliptic.direct
