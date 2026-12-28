module

public import LayerCount
public import Board

/-!
Horizontal shortcuts. A shortcut has two witnesses, one of short
ambient displacement and one of bounded horizontal word length. There
is no requirement that a single group element witness both properties.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box

open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] {D S T U V : Set G}
  {A B Y Z : Set X} {x y z : X} {a b : ℕ}

theorem stepOne (u : Step D x y) : Step (D^1) x y := by rwa [pow_one]

theorem stepAdd (u : Step (D^a) x y) (v : Step (D^b) y z) : Step (D^(a+b)) x z := by
  rw [Nat.add_comm,pow_add]
  exact v.comp u

theorem smallerStep (h : Test D) (v : Step (D^a) x y) (p : a ≤ b) : Step (D^b) x y :=
  v.mono (pow_subset_pow_right h.one p)

theorem toStep (u : Step (S^a) x y) (v : S ⊆ D) : Step (D^a) x y :=
  u.mono (pow_subset_pow_left v)

abbrev Tight (S D : Set G) (A : Set X) := Visible D (Reach S A)

theorem tiny (u : Tight S D A) (f : D.Finite) : Small S A D.ncard :=
  fun x => (Ordered.countStep f x).sub fun _ p => u p

def Guide (S D : Set G) (x y : X) := Step (D^3) x y ∧ Step (S^(D.ncard+2)) x y

structure Bounds (S T D : Set G) : Prop where
  hor : Test S
  amb : Test T
  test : Test D
  subH : S ⊆ D
  subA : T ⊆ D

namespace Bounds
variable (u : Bounds S T D)
include u

theorem direct (e : Step S x y) : Guide S D x y :=
  ⟨(e.mono u.subH).mono (u.test.inc (by decide)),e.mono (u.hor.inc (by omega))⟩

theorem bridge {p r : X} (h : Tight S D A) (a : Step S x p) (b : Reach S A p r)
    (c : Step S r y) : Guide S D x y :=
  ⟨stepAdd (stepAdd (stepOne (a.mono u.subH)) (stepOne (h b))) (stepOne (c.mono u.subH)),
    (tiny h u.test.fin).bridge u.hor a b c⟩

theorem shortcutFrom (h : Tight S D A) (hx : x ∈ B) (p : Reach S (A ∪ B) x y) :
    ∃ z, Chain (Guide S D) B x z ∧ (y = z ∨ ∃ a, Step S z a ∧ Reach S A a y) := by
  induction p with
  | refl => exact ⟨x,.refl hx,.inl rfl⟩
  | @tail y w _ e hw ih =>
    obtain ⟨z,hz,q⟩ := ih
    by_cases m : w ∈ B
    · refine ⟨w,hz.tail ?_ m,.inl rfl⟩
      rcases q with rfl|⟨a,v,s⟩
      · exact u.direct e
      exact u.bridge h v s e
    have t := hw.resolve_right m
    refine ⟨z,hz,.inr ?_⟩
    rcases q with rfl|⟨a,v,s⟩
    · exact ⟨w,e,.refl t⟩
    exact ⟨a,v,s.tail e t⟩

theorem nearbyVisit (h : Tight S D A) (hx : x ∈ B) (p : Reach S (A ∪ B) x y) :
    ∃ z, Chain (Guide S D) B x z ∧ Step (D^3) z y := by
  obtain ⟨z,b,t⟩ := u.shortcutFrom h hx p
  refine ⟨_,b,?_⟩
  rcases t with rfl|⟨a,v,s⟩
  · exact (u.test.pow _).refl _
  exact (u.bridge h v s (u.hor.refl _)).1

theorem reverse (p : Guide S D x y) : Guide S D y x :=
  ⟨p.1.symm (u.test.pow _),p.2.symm (u.hor.pow _)⟩

theorem shortcut (h : Tight S D A) (hd : Test V) (d : D ⊆ V)
    (b : Visible (V^a) (Chain (Guide S D) B)) : Tight S (V^(3+a+3)) (A ∪ B) := by
  intro x y path
  by_cases hit : ∃ z ∈ B, Reach S (A ∪ B) x z
  · obtain ⟨z,hz,p⟩ := hit
    obtain ⟨l,v,g⟩ := u.nearbyVisit h hz (p.symm u.hor)
    obtain ⟨r,w,m⟩ := u.nearbyVisit h hz ((p.symm u.hor).trans path)
    exact stepAdd (stepAdd (toStep (g.symm (u.test.pow _)) d)
      (b ((v.symm (fun q => u.reverse q)).trans w))) (toStep m d)
  have s : Reach S A x y := reach_in A x
    (fun t p => p.right.resolve_right (fun w => hit ⟨t,w,p⟩)) path
  exact ((h s).mono d).mono (hd.inc (by omega))

theorem trap (h : Tight S D B) (p : Reach S Y x y)
    (inside : ∀ z ∈ Y, Guide S D x z → z ∈ B) : Reach S B x y := by
  induction p with
  | refl hx => exact .refl (inside _ hx (u.direct (u.hor.refl _)))
  | tail _ e hy ih => exact ih.tail e (inside _ hy (u.bridge h (u.hor.refl _) ih e))

end Bounds

theorem chain_reach (p : Chain (Step S) A x y) : Reach S A x y := by
  induction p with
  | refl a => exact .refl a
  | tail _ e a b => exact b.tail e a

theorem reach_chain (p : Reach S A x y) : Chain (Step S) A x y := by
  induction p with
  | refl a => exact .refl a
  | tail _ e a b => exact b.tail e a

theorem liftChain {k : ℕ} {E : X → X → Prop} (h : Tight (D^b) U B)
    (t : Test D) (f : ∀ x ∈ A, ∃ y ∈ B, Step (D^a) y x)
    (lift : ∀ x y, E x y → Step (D^k) x y) (le : a+k+a ≤ b)
    (s : D ⊆ V) (v : U ⊆ V) :
    Visible (V^(a+1+a)) (Chain E A) := by
  intro x y p
  obtain ⟨z,hz,l⟩ := f x p.left
  have ex : ∃ w, Reach (D^b) B z w ∧ Step (D^a) w y := by
    induction p with
    | refl => exact ⟨z,.refl hz,l⟩
    | @tail y u _ e m ih =>
      obtain ⟨r,a₁,d⟩ := ih
      obtain ⟨w,b₁,c⟩ := f u m
      exact ⟨w,a₁.tail (smallerStep t (stepAdd (stepAdd d (lift _ _ e))
        (c.symm (t.pow _))) le) b₁,c⟩
  obtain ⟨w,r,m⟩ := ex
  exact stepAdd (stepAdd (toStep (l.symm (t.pow _)) s) (stepOne ((h r).mono v))) (toStep m s)

end Weiss.Box
