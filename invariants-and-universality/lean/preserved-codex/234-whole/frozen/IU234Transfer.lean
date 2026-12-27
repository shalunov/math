import IU234Products
import IUAnalyticBairePullback

/-! Assembly for §2.3.4 only. The historical single-collision provider is an explicit input. -/
open Set Function Topology Filter MeasureTheory
open InvariantsUniversality.ThirdPower InvariantsUniversality.Resampling
open InvariantsUniversality.Chapter4.AnalyticBaire
noncomputable section
namespace IU234
universe u v

structure Row (E : Tape → Tape → Prop) (P : ER.{u} → Type (u+1)) where
  R : ER.{u}
  f : Tape → R.X
  mf : Measurable f
  hom : Hom E R.rel f
  J : Type u
  [count : Countable J]
  F : J → ER.{u}
  g : ∀ j, (F j).X → R.X
  mg : ∀ j, Measurable (g j)
  red : ∀ j, Red (F j).rel R.rel (g j)
  prod : ∀ j, P (F j)

attribute [instance] Row.count

variable {E : Tape → Tape → Prop} {P : ER.{u} → Type (u+1)}

def collision (R F : ER.{u}) (f : Tape → R.X) (g : F.X → R.X) : Set Tape :=
  {x | ∃ y, R.rel (f x) (g y)}

/-- Only data for a single live collision, before any product or copy is supplied. -/
def Local (E : Tape → Tape → Prop) (R F : ER.{u}) (f : Tape → R.X) (g : F.X → R.X) :=
  let A := collision R F f g
  ¬ IsMeagre A →
    AnalyticSet A ∧
    (∀ x y : Tape, {i | x i ≠ y i}.Finite → (x ∈ A ↔ y ∈ A)) ∧
    ∃ a : Tape → F.X, BaireMap a ∧ Hom E F.rel a ∧ ∀ x ∈ A, R.rel (f x) (g (a x))

def Forwarded (E : Tape → Tape → Prop) :=
  ∀ (R F : ER.{u}) (f : Tape → R.X) (g : F.X → R.X),
    Measurable f → Hom E R.rel f → Measurable g → Red F.rel R.rel g → Local E R F f g

def Row.A (o : Row E P) (j : o.J) := collision o.R (o.F j) o.f (o.g j)

def Row.result (o : Row E P) (h : Tape → Tape) :=
  (∃ z, ∀ x, o.R.rel (o.f (h x)) z) ∨
  (∀ x j y, ¬ o.R.rel (o.f (h x)) (o.g j y))

def Simultaneous (E : Tape → Tape → Prop) (P : ER.{u} → Type (u+1)) :=
  ∀ (I : Type v) [Countable I] (o : I → Row E P) (C : Set Tape), C ∈ residual Tape →
    ∃ h, Copy E C h ∧ ∀ i, (o i).result h

theorem polish_tape : PolishSpace Tape := by
  let : ∀ _ : ℕ, PolishSpace Bool := fun _ => inferInstance
  exact PolishSpace.mk

/-- Countably many live witnesses are erased on one copy. No countability or
nonemptiness convention for the index sets is needed beyond the given instances. -/
theorem assemble (erase : Erases.{u,v} E P) {I : Type v} [Countable I] (o : I → Row E P)
    (old : ∀ i j, Local E (o i).R ((o i).F j) (o i).f ((o i).g j))
    (C : Set Tape) (hC : C ∈ residual Tape) :
    ∃ h, Copy E C h ∧ ∀ i, (o i).result h := by
  classical
  let : PolishSpace Bool := inferInstance
  let : PolishSpace Tape := polish_tape
  let Hit (i : I) := ∃ j, ¬ IsMeagre ((o i).A j)
  let H := {i : I // Hit i}
  choose j good using fun i : H => (show ∃ j, ¬ IsMeagre ((o i.val).A j) from i.property)
  let F (i : H) := (o i.val).F (j i)
  have live (i : H) : (o i.val).A (j i) ∈ residual Tape ∧
      ∃ a : Tape → (F i).X, BaireMap a ∧ Hom E (F i).rel a ∧
        ∀ x ∈ (o i.val).A (j i), (o i.val).R.rel ((o i.val).f x) ((o i.val).g (j i) (a x)) := by
    obtain ⟨ana,tail,sel⟩ := old i.val (j i) (good i)
    exact ⟨category_tail_full (X := fun _ => Bool) (analytic_baire ana) tail (good i),sel⟩
  choose a ba hom cover using fun i : H => (live i).2
  have pos : ∀ᶠ x in residual Tape, ∀ i : H, x ∈ (o i.val).A (j i) :=
    eventually_countable_forall.mpr fun i => (live i).1
  have neg : ∀ᶠ x in residual Tape, ∀ i, ¬ Hit i → ∀ k, x ∉ (o i).A k := by
    refine eventually_countable_forall.mpr fun i => ?_
    by_cases hi : Hit i
    · exact Eventually.of_forall fun _ no => (no hi).elim
    have each : ∀ᶠ x in residual Tape, ∀ k, x ∉ (o i).A k :=
      eventually_countable_forall.mpr fun k => show IsMeagre ((o i).A k) from
        by_contra fun hm => hi ⟨k,hm⟩
    exact each.mono fun _ hx _ => hx
  obtain ⟨h,⟨cont,inj,red,ran⟩,out⟩ := erase H F (fun i => (o i.val).prod (j i))
    a ba hom _ (inter_mem hC (inter_mem pos neg))
  refine ⟨h,⟨cont,inj,red,fun x => (ran x).1⟩,fun i => ?_⟩
  by_cases hi : Hit i
  · let t : H := ⟨i,hi⟩
    left
    refine ⟨(o i).g (j t) (a t (h zero)),fun x => ?_⟩
    exact (o i).R.eqv.trans (cover t _ ((ran x).2.1 t))
      (((o i).red (j t) _ _).mp (out t x zero))
  · exact Or.inr fun x k y hy => (ran x).2.2 i hi k ⟨y,hy⟩

theorem from_forwarded (erase : Erases.{u,v} E P) (old : Forwarded.{u} E) :
    Simultaneous.{u,v} E P := by
  intro I _ o
  exact assemble erase o fun i j => old _ _ _ _ (o i).mf (o i).hom ((o i).mg j) ((o i).red j)

end IU234
