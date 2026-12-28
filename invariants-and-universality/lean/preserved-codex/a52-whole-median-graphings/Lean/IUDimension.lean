import IUSharp
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
Actual partitions with a bound on the number of classes met by every
ball. The separated-subset formulation does not select representatives.
The compactness argument in this file is used only for ordinary dimension.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}

open Filter
open scoped ENat
variable {r b D : ℕ} {E : X → X → Prop} {x y : X} {S : Set X}

structure Partition (G : SimpleGraph X) (D r b : ℕ) (E : X → X → Prop) : Prop where
  eqv : Equivalence E
  bounded : ∀ x y, E x y → Near G b x y
  mult : ∀ (x : X) (A : Finset X), (∀ y ∈ A, Near G r x y) →
    (∀ y ∈ A, ∀ z ∈ A, E y z → y = z) → A.card ≤ D+1

def AsdimLE (G : SimpleGraph X) (D : ℕ) :=
  ∀ r : ℕ, 0 < r → ∃ b E, Partition G D r b E

def dimension (P : ℕ → Prop) : ℕ∞ := if h : ∃ n, P n then ↑(Nat.find h) else ⊤

def asdim (G : SimpleGraph X) := dimension (AsdimLE G)

theorem dimension_le {P : ℕ → Prop} (h : P D) : dimension P ≤ (D : ℕ∞) := by
  have e : ∃ n, P n := ⟨D,h⟩
  rw [dimension,dite_eq_left e, Nat.cast_le]
  exact Nat.find_min' e h

theorem dimension_finite {P : ℕ → Prop} (h : dimension P < ⊤) : ∃ n, P n := by
  by_contra he
  rw [dimension,dite_eq_right he] at h
  exact lt_irrefl _ h

def clusters (G : SimpleGraph X) (r : ℕ) (c : X → Fin (D+1)) (x y : X) :=
  ∃ i, F G (r+r) {z | c z = i} x y

theorem cluster_partition {c : X → Fin (D+1)}
    (hc : ∀ i, Bound G (r+r) {x | c x = i} b) :
    Partition G D r b (clusters G r c) := by
  constructor
  · refine ⟨fun x => ⟨c x,F.start rfl⟩,fun ⟨i,h⟩ => ⟨i,h.symm⟩,?_⟩
    rintro x y z ⟨i,a⟩ ⟨j,f⟩
    have e : i = j := Eq.trans (Eq.symm a.right) f.left
    subst j
    exact ⟨i,a.trans f⟩
  · rintro x y ⟨i,f⟩
    exact hc i f
  · intro x A near inj
    have t : Set.InjOn c A := fun y hy z hz e => inj _ hy _ hz
      ⟨c z,F.step (F.start e) (near_add (near_symm (near _ hy)) (near _ hz)) rfl⟩
    rw [← card_image_of_injOn t]
    simpa only [Fintype.card_fin] using card_le_univ (A.image c)

theorem chainReach (f : F G r S x y) : G.Reachable x y := by
  induction f with
  | start => exact .rfl
  | step _ l _ ih => exact ih.trans (near_reach l)

theorem Local.ordinary (h : Local G D) : AsdimLE G D := by
  intro r _
  obtain ⟨b,hb⟩ := h (r+r)
  have patch (C : G.ConnectedComponent) (Y : Finset X) :
      ∃ c : X → Fin (D+1), ∀ i, Bound G (r+r) {x | x ∈ (↑Y : Set X) ∩ C.supp ∧ c x = i} b :=
    hb C _ (Y.finite_toSet.inter_of_left _) Set.inter_subset_right
  choose c hc using patch
  let U : Ultrafilter (Finset X) := Ultrafilter.of atTop
  have sel (C : G.ConnectedComponent) (x : X) :
      ∃ i : Fin (D+1), ∀ᶠ Y : Finset X in U, c C Y x = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall (fun Y => ⟨_,rfl⟩))
  choose a ha using sel
  let color (x : X) := a (G.connectedComponentMk x) x
  refine ⟨b,_,cluster_partition (c:=color) ?_⟩
  intro i x y f
  let C := G.connectedComponentMk x
  have good (z : X) (hz : G.Reachable x z) (e : color z = i) :
      ∀ᶠ Y : Finset X in U, z ∈ (↑Y : Set X) ∩ C.supp ∧ c C Y z = i := by
    have eq : G.connectedComponentMk z = C := ConnectedComponent.sound hz.symm
    have t : ∀ᶠ Y : Finset X in U, {z} ≤ Y :=
      (eventually_ge_atTop ({z} : Finset X)).filter_mono (Ultrafilter.of_le _)
    have w : a C z = i := by unfold color at e; rwa [eq] at e
    exact (t.and (ha C z)).mono fun _ v =>
      ⟨⟨v.1 (mem_singleton_self _),eq⟩,v.2.trans w⟩
  have q : ∀ᶠ Y : Finset X in U, F G (r+r) {z | z ∈ (↑Y : Set X) ∩ C.supp ∧ c C Y z = i} x y := by
    induction f with
    | start e => exact (good x .rfl e).mono (fun _ m => F.start m)
    | step s l e ih =>
      exact (ih.and (good _ ((chainReach s).trans (near_reach l)) e)).mono
        (fun _ v => v.1.step l v.2)
  obtain ⟨Y,hy⟩ := q.exists
  exact hc C Y i hy

theorem ordinarySharp (M : Median G) (hD : CubeBound G D) : asdim G ≤ (D : ℕ∞) :=
  dimension_le (localSharp M hD).ordinary

end IUMedian
