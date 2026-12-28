import GH.Base
import MedianWalls

/-!
The hypotheses are stated on the vertices of each component with the
original path metric. There is no specified system of halfspaces or medians.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}

abbrev V (C : G.ConnectedComponent) := ↥C.supp

variable {C : G.ConnectedComponent}

def d (x y : V C) := G.dist x.val y.val

theorem compReach (x y : V C) : G.Reachable x.val y.val :=
  C.reachable_of_mem_supp x.property y.property

theorem d_near {n : ℕ} {x y : V C} : d x y ≤ n ↔ Near G n x.val y.val := by
  rw [Near, ← (compReach x y).coe_dist_eq_edist, Nat.cast_le]
  rfl

theorem sym (x y : V C) : d x y = d y x := SimpleGraph.dist_comm

@[simp] theorem zeroD (x : V C) : d x x = 0 := SimpleGraph.dist_self

@[simp] theorem d_zero {x y : V C} : d x y = 0 ↔ x = y :=
  (compReach x y).dist_eq_zero_iff.trans Subtype.val_inj

theorem tri (x y z : V C) : d x z ≤ d x y + d y z :=
  (compReach x y).dist_triangle_left _

theorem d_step {x y : V C} (hne : x ≠ y) :
    ∃ z, d x z = 1 ∧ d x y = d z y + 1 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (mt d_zero.mp hne)
  rcases near_succ.mp (d_near.mp hn.le) with he|⟨z,hz,hzy⟩
  · exact (hne (Subtype.ext he)).elim
  let t : V C := ⟨z, C.mem_supp_of_adj_mem_supp x.property hz⟩
  have ht : d x t = 1 := dist_eq_one_iff_adj.mpr hz
  have hh : d t y ≤ n := d_near.mpr hzy
  exact ⟨t,ht,by have := tri x t y; omega⟩

def Bt (x w y : V C) := d x y = d x w + d w y

def MedianAt (x y z m : V C) := Bt x m y ∧ Bt x m z ∧ Bt y m z

def Median (G : SimpleGraph X) : Prop :=
  ∀ (C : G.ConnectedComponent) (x y z : V C), ∃! m, MedianAt x y z m

/-- Every isometrically embedded Hamming cube has at most D axes.
The index set I need not itself be finite. A cube ranges over all
subsets of a finite coordinate set F. -/
def CubeBound (G : SimpleGraph X) (D : ℕ) : Prop :=
  ∀ (C : G.ConnectedComponent) (I : Type u) (F : Finset I) (f : Finset I → V C),
    (∀ A ⊆ F, ∀ B ⊆ F, d (f A) (f B) = (A \ B).card + (B \ A).card) → F.card ≤ D

namespace Bt
variable {x y z a b : V C}

theorem flip (h : Bt x a y) : Bt y a x := by
  unfold Bt at *
  rw [sym y x, sym y a, sym a x, Nat.add_comm]
  exact h

theorem first (h : Bt x a y) (hy : Bt x y z) : Bt x a z := by
  unfold Bt at *
  have := tri x a z
  have := tri a y z
  omega

theorem middle (h : Bt x a y) (hy : Bt x y z) : Bt a y z := by
  unfold Bt at *
  have := tri x a z
  have := tri a y z
  omega

theorem adj (h : Bt x a y) (e : d x y = 1) : a = x ∨ a = y := by
  unfold Bt at h
  by_cases t : d x a = 0
  · exact .inl (d_zero.mp t).symm
  · exact .inr (d_zero.mp (by omega))

end Bt

variable (M : Median G)
include M

/-- Intersecting the two intervals from x shortens both to the
interval ending at their common median. -/
theorem jointBt {x y z t w : V C} (ht : MedianAt x y z t)
    (hy : Bt x w y) (hz : Bt x w z) : Bt x w t := by
  obtain ⟨m,hm,_⟩ := M C w y z
  have hs : MedianAt x y z m := ⟨(hm.1.flip.first hy.flip).flip,
    (hm.2.1.flip.first hz.flip).flip,hm.2.2⟩
  have he := (M C x y z).unique hs ht
  rw [← he]
  exact (hm.1.flip.middle hy.flip).flip

theorem gate {x y z t w : V C} (ht : MedianAt x y z t) (hw : Bt x w y) :
    Bt z t w := by
  obtain ⟨a,ha,_⟩ := M C x z w
  have hax := jointBt M ht (ha.2.1.first hw) ha.1
  exact ((hax.middle ht.2.1).flip).first ha.2.2

/-- Edge sides are defined by a single test of distances. -/
def front (x y : V C) : Set (V C) := {z | d z x < d z y}

theorem edge_split {x y : V C} (e : d x y = 1) (z : V C) :
    Bt z x y ∨ Bt z y x := by
  obtain ⟨a,ha,_⟩ := M C x y z
  rcases ha.1.adj e with rfl|rfl
  · exact .inl ha.2.2.flip
  · exact .inr ha.2.1.flip

theorem front_iff {x y z : V C} (e : d x y = 1) :
    z ∈ front x y ↔ Bt z x y := by
  change d z x < d z y ↔ _
  rcases edge_split M e z with h|h
  · exact iff_of_true (by unfold Bt at h; omega) h
  · have := sym y x
    unfold Bt at *
    omega

theorem opp_front {x y : V C} (e : d x y = 1) :
    (front x y)ᶜ = front y x := by
  ext z
  change (¬ d z x < d z y) ↔ d z y < d z x
  have := sym x y
  rcases edge_split M e z with h|h <;> unfold Bt at h <;> omega

def Conv (A : Set (V C)) : Prop := ∀ ⦃x y z⦄, x ∈ A → y ∈ A → Bt x z y → z ∈ A

theorem front_conv {a b : V C} (e : d a b = 1) : Conv (front a b) := by
  intro x y w hx hy hw
  obtain ⟨t,ht,_⟩ := M C x y b
  have hat : Bt b a t := jointBt M (x:=b) (y:=x) (z:=y)
    ⟨ht.2.1.flip, ht.2.2.flip, ht.1⟩ ((front_iff M e).mp hx).flip ((front_iff M e).mp hy).flip
  exact (front_iff M e).mpr (hat.first (gate M ht hw)).flip

end IUMedian

