import IUA41Degrees
import Mathlib.Topology.MetricSpace.Perfect

/-! Physical tape degrees of Invariants and Universality. No measurability
of a section of the degree quotient is used. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.InvariantChoice.FiniteSlices
open IUA41

namespace PFJ

def rep (d : Degree) : Cantor := (actualDegree_surjective d).choose

@[simp] theorem deg_rep (d : Degree) : actualDegree (rep d) = d :=
  (actualDegree_surjective d).choose_spec

def Below (a b : Degree) : Prop := ActualTuringLe (rep a) (rep b)
scoped infix:50 " ≼ " => PFJ.Below

theorem Below.refl (a : Degree) : a ≼ a := ActualTuringLe.refl _
theorem Below.trans {a b c : Degree} (h : a ≼ b) (g : b ≼ c) : a ≼ c :=
  ActualTuringLe.trans h g
theorem Below.antisymm {a b : Degree} (h : a ≼ b) (g : b ≼ a) : a = b := by
  simpa using (actualDegree_eq_iff (rep a) (rep b)).mpr ⟨h,g⟩

@[simp] theorem below_real (x y : Cantor) :
    actualDegree x ≼ actualDegree y ↔ ActualTuringLe x y := by
  constructor
  · intro h
    exact (eq_le (deg_rep (actualDegree x)).symm).trans
      (ActualTuringLe.trans h (eq_le (deg_rep (actualDegree y))))
  · intro h
    exact (eq_le (deg_rep (actualDegree x))).trans
      (h.trans (eq_le (deg_rep (actualDegree y)).symm))

def dj (a b : Degree) : Degree := actualDegree (pair (rep a) (rep b))

theorem le_dj_left (a b : Degree) : a ≼ dj a b := by
  simpa only [deg_rep, dj] using (below_real _ _).mpr (pairL (rep a) (rep b))
theorem le_dj_right (a b : Degree) : b ≼ dj a b := by
  simpa only [deg_rep, dj] using (below_real _ _).mpr (pairR (rep a) (rep b))

@[simp] theorem dj_below {a b c : Degree} : dj a b ≼ c ↔ a ≼ c ∧ b ≼ c := by
  constructor
  · exact fun h => ⟨(le_dj_left _ _).trans h, (le_dj_right _ _).trans h⟩
  rintro ⟨h,g⟩
  simpa only [deg_rep, dj] using (below_real _ _).mpr
    (pairLE (x := rep a) (y := rep b) (z := rep c) h g)

theorem dj_real (x y : Cantor) : dj (actualDegree x) (actualDegree y) = actualDegree (pair x y) := by
  apply Below.antisymm
  · exact dj_below.mpr ⟨(below_real _ _).mpr (pairL x y), (below_real _ _).mpr (pairR x y)⟩
  obtain ⟨t,ht⟩ := actualDegree_surjective (dj (actualDegree x) (actualDegree y))
  have hx := le_dj_left (actualDegree x) (actualDegree y)
  have hy := le_dj_right (actualDegree x) (actualDegree y)
  rw [← ht] at hx hy ⊢
  exact (below_real _ _).mpr (pairLE ((below_real _ _).mp hx) ((below_real _ _).mp hy))

theorem below_ext {a b : Degree} (h : ∀ c, a ≼ c ↔ b ≼ c) : a = b :=
  Below.antisymm ((h b).mpr (Below.refl _)) ((h a).mp (Below.refl _))

private theorem face_exists (a : Degree) (S : Finset Cantor) :
    ∃ d : Degree, ∀ c, d ≼ c ↔ a ≼ c ∧ ∀ x ∈ S, actualDegree x ≼ c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨a, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨dj d (actualDegree x), fun c => ?_⟩
    simp only [dj_below, hd, Finset.forall_mem_insert]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩, fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

def face (a : Degree) (S : Finset Cantor) : Degree := (face_exists a S).choose

theorem face_below {a c : Degree} {S : Finset Cantor} :
    face a S ≼ c ↔ a ≼ c ∧ ∀ x ∈ S, actualDegree x ≼ c :=
  (face_exists a S).choose_spec c

@[simp] theorem face_empty (a : Degree) : face a ∅ = a :=
  below_ext fun _ => by simp [face_below]

theorem le_face (a : Degree) (S : Finset Cantor) : a ≼ face a S :=
  (face_below.mp (Below.refl _)).1

theorem point_le_face (a : Degree) {x : Cantor} {S : Finset Cantor} (hx : x ∈ S) :
    actualDegree x ≼ face a S := (face_below.mp (Below.refl (face a S))).2 x hx

theorem mono_face {a b : Degree} {S T : Finset Cantor} (h : a ≼ b) (hs : S ⊆ T) :
    face a S ≼ face b T :=
  face_below.mpr ⟨h.trans (le_face _ _), fun _ hx => point_le_face b (hs hx)⟩

theorem union_face (a : Degree) (S T : Finset Cantor) :
    face a (S ∪ T) = dj (face a S) (face a T) := by
  apply below_ext
  intro c
  simp only [dj_below, face_below, Finset.mem_union]
  exact ⟨fun h => ⟨⟨h.1,fun x hx => h.2 x (.inl hx)⟩,⟨h.1,fun x hx => h.2 x (.inr hx)⟩⟩,
    fun h => ⟨h.1.1,fun x hx => hx.elim (h.1.2 x) (h.2.2 x)⟩⟩

/-- Lower bounds are tested against every degree in the actual quotient. -/
def Meet (u v w : Degree) : Prop := ∀ d : Degree, d ≼ w ↔ d ≼ u ∧ d ≼ v

theorem meet_self (u : Degree) : Meet u u u := fun _ => ⟨fun h => ⟨h,h⟩, fun h => h.1⟩

def cone (a : Degree) : Set Degree := {b | a ≼ b}
def OnCone (p : Degree → Prop) : Prop := ∃ s : Degree, ∀ a, s ≼ a → p a
def Inc (x y : Degree) : Prop := ¬ x ≼ y ∧ ¬ y ≼ x
def Inv (f : Cantor → Cantor) : Prop :=
  ∀ x y, actualDegree x = actualDegree y → actualDegree (f x) = actualDegree (f y)
def induced (f : Cantor → Cantor) (d : Degree) : Degree := actualDegree (f (rep d))
theorem induced_real {f : Cantor → Cantor} (hi : Inv f) (x : Cantor) :
    induced f (actualDegree x) = actualDegree (f x) := hi _ _ (deg_rep _)

def DBorel (A : Set Degree) : Prop := MeasurableSet (actualDegree ⁻¹' A)
def ConstCone (F : Degree → Degree) : Prop := ∃ c, OnCone fun a => F a = c
def DomCone (F : Degree → Degree) : Prop := OnCone fun a => a ≼ F a

end PFJ
