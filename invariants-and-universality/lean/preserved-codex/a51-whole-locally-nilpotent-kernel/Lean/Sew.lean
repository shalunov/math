module

public import Shortcut

/-!
Displacement-controlled gluing. Old cuts remain protected on the
whole space. New points are added at a horizontal shortcut distance,
outside the old ambient neighborhood.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box

open Classical Set
open scoped Pointwise

variable {G X J : Type*} [Group G] [MulAction G X] {D S T U V : Set G}
  {A B Y Z : Set X} {x y z : X} {a b : ℕ} {W N : J → Set X}

def added (S T D : Set G) (A B : Set X) :=
  {y | ∃ x ∈ B, Guide S D x y} \ tube T A

def sew (S T D : Set G) (W N : J → Set X) (j : J) :=
  W j ∪ added S T D (W j) (N j)

theorem separated (ta : Tight T V A) (tb : Tight T V B) (ht : Test T)
    (sep : ∀ x ∈ A, ∀ y ∈ B, ¬Step T x y) : Tight T V (A ∪ B) := by
  intro x y h
  rcases h.left with hx|hx
  · apply ta
    refine reach_in A x ?_ h
    intro z p
    refine p.propagate hx ?_
    rintro a b _ h e (u|u)
    · exact u
    exact (sep _ h _ u e).elim
  apply tb
  refine reach_in B x ?_ h
  intro z p
  refine p.propagate hx ?_
  rintro a b _ h e (u|u)
  · exact (sep _ u _ h (e.symm ht)).elim
  exact u

namespace Bounds

variable (u : Bounds S T D)
include u

theorem cutNext (h : Tight T D A) (w : Tight (D^11) U B)
    (ht : Test V) (l : D ⊆ V) (v : U ⊆ V) :
    Tight T (V^40) (A ∪ added S T D A B) := by
  have t : Visible (V^(3+1+3)) (Chain (Step T) (added S T D A B)) := by
    refine liftChain (k := 1) w u.test ?_ (fun _ _ e => stepOne (e.mono u.subA)) (by decide) l v
    rintro _ ⟨⟨x,hx,e⟩,_⟩
    exact ⟨_,hx,e.1⟩
  intro x y path
  exact separated (V := V^40) (A := A) (B := added S T D A B)
    (fun {_ _} p => ((h p).mono l).mono (ht.inc (by decide)))
    (fun {_ _} p => smallerStep ht (t (reach_chain p)) (by decide)) u.amb
    (fun x hx _ hy e => hy.2 ⟨x,hx,e⟩) path

theorem protectNext (h : Tight S D (tube T A)) (w : Tight (D^11) U B)
    (ht : Test V) (l : D ⊆ V) (v : U ⊆ V) :
    Tight S (V^40) (tube T (A ∪ added S T D A B)) := by
  have t : Visible (V^(4+1+4)) (Chain (Guide S D) (tube T (added S T D A B))) := by
    refine liftChain (k := 3) w u.test ?_ (fun _ _ e => e.1) (by decide) l v
    rintro _ ⟨z,⟨⟨x,hx,e⟩,_⟩,s⟩
    exact ⟨x,hx,stepAdd e.1 (stepOne (s.mono u.subA))⟩
  rw [tube_union]
  exact fun {_ _} p => smallerStep ht (u.shortcut h ht l t p) (by decide)

theorem restNext (h : Tight S D (remaining A W))
    (protect : ∀ j, Tight S D (tube T (W j)))
    (bound : Visible U (Chain (Guide S D) (remaining B N)))
    (ht : Test V) (l : D ⊆ V) (v : U ⊆ V) :
    Tight S (V^40) (remaining (A ∪ B) (sew S T D W N)) := by
  let Y := remaining (A ∪ B) (sew S T D W N)
  intro x y p
  by_cases hit : ∃ j z, z ∈ N j ∧ Reach S Y x z
  · obtain ⟨j,z,hz,e⟩ := hit
    have inner (t) (m : t ∈ Y) (r : Guide S D z t) : t ∈ tube T (W j) := by
      by_contra fail
      exact (remaining_iff.mp m).2 j (.inr ⟨⟨z,hz,r⟩,fail⟩)
    have a := u.trap (protect j) (e.symm u.hor) inner
    have b := u.trap (protect j) ((e.symm u.hor).trans p) inner
    exact ((protect j ((a.symm u.hor).trans b)).mono l).mono (ht.inc (by decide))
  have b : Visible (V^1) (Chain (Guide S D) (remaining B N)) :=
    fun p => stepOne ((bound p).mono v)
  refine smallerStep ht (u.shortcut h ht l b (reach_in _ x ?_ p)) (by decide)
  intro z e
  obtain ⟨hz,q⟩ := remaining_iff.mp e.right
  rcases hz with m|m
  · exact .inl (remaining_iff.mpr ⟨m,fun j a => q j (.inl a)⟩)
  exact .inr (remaining_iff.mpr ⟨m,fun j a => hit ⟨j,z,a,e⟩⟩)

end Bounds

variable [MeasurableSpace X]

structure Assembled (S T D : Set G) (Y : Set X) (W : J → Set X) : Prop where
  meas : ∀ j, MeasurableSet (W j)
  cut : ∀ j, Tight T D (W j)
  protect : ∀ j, Tight S D (tube T (W j))
  rest : Tight S D (remaining Y W)

structure Pieces (S D U : Set G) (Y : Set X) (N : J → Set X) : Prop where
  meas : ∀ j, MeasurableSet (N j)
  cut : ∀ j, Tight (D^11) U (N j)
  rest : Visible U (Chain (Guide S D) (remaining Y N))

namespace Assembled

theorem start (S T D : Set G) : Assembled S T D (∅ : Set X) (fun _ : J => ∅) := by
  refine ⟨fun _ => MeasurableSet.empty,fun _ {_ _} p => p.left.elim,?_,fun {_ _} p => p.left.1.elim⟩
  intro j x y h
  obtain ⟨_,a,_⟩ := h.left
  exact a.elim

theorem enlarge {A' : Set X} (h : Assembled S T D A W) (l : A' ⊆ A) (u : D ⊆ U) :
    Assembled S T U A' W :=
  ⟨h.meas,fun j {_ _} v => (h.cut j v).mono u,fun j {_ _} v => (h.protect j v).mono u,
    fun {_ _} v => (h.rest (v.mono Subset.rfl (fun _ a => ⟨l a.1,a.2⟩))).mono u⟩

theorem finish (h : Assembled S T D A W) (f : D.Finite) (a : MeasurableSet A) :
    Weiss.Barrier S T D.ncard A (fun j => W j ∩ A) :=
  Building.finish ⟨h.meas,fun i => tiny (h.cut i) f,fun i => tiny (h.protect i) f,
    tiny h.rest f⟩ a

theorem next [Countable G] [StandardBorelSpace X] (h : Assembled S T D A W)
    (ha : BorelAction G X) (u : Bounds S T D) (w : Pieces S D U B N)
    (ht : Test V) (l : D ⊆ V) (v : U ⊆ V) :
    Assembled S T (V^40) (A ∪ B) (sew S T D W N) := by
  refine ⟨?_,fun j => u.cutNext (h.cut j) (w.cut j) ht l v,
    fun j => u.protectNext (h.protect j) (w.cut j) ht l v,
    u.restNext h.rest h.protect w.rest ht l v⟩
  intro j
  apply (h.meas j).union
  refine MeasurableSet.diff ?_ (ha.tube T (h.meas j))
  have m : BorelRel (Guide S D : X → X → Prop) :=
    (ha.step (D^3)).and (ha.step (S^(D.ncard+2)))
  exact ha.ex_orbit (p := fun y x => x ∈ N j ∧ Guide S D x y) measurable_id
    (Borel.and (measurable_snd (w.meas j)) (m.pull measurable_snd measurable_fst))
    (fun _ _ p => (p.2.1.symm (u.test.pow _)).orbit)

end Assembled
end Weiss.Box
