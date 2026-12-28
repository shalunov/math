import IUPalette
import IURows

/-!
Construct all input objects of the original eight-module proof. The
component index is the mathematical quotient by reachable vertices.
It has no measurable structure and no section is ever requested.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]

variable {C : G.ConnectedComponent}

omit [MeasurableSpace X] in
theorem in_component (x : V C) {z : X} (hz : G.Reachable x.val z) : z ∈ C.supp :=
  (ConnectedComponent.sound hz.symm).trans x.property

structure Setup (G : SimpleGraph X) where
  B : BG G
  M : Median G
  D : ℕ
  hd : 0 < D
  cub : CubeBound G D
  r : ℕ
  hr : 0 < r
  m : ℕ
  c : X → ℕ
  mc : Measurable c
  low : ∀ x, c x < m
  proper : Proper G r c

namespace Setup
variable (P : Setup G)

def scheme (C : G.ConnectedComponent) : Scheme (V C) where
  d := d
  symm := sym
  diag := zeroD
  tri := tri
  r := P.r
  color x := P.c x.val
  proper x y eq h := Subtype.ext (P.proper x.val y.val eq (d_near.mp h))

def disk (x : V C) (r : ℕ) : Finset (V C) :=
  ((P.B.finite_ball r x.val).preimage (f:=@Subtype.val X (· ∈ C.supp))
    Subtype.val_injective.injOn).toFinset

theorem disk_mem (x : V C) (n : ℕ) (y : V C) : y ∈ P.disk x n ↔ d x y ≤ n := by
  unfold disk
  rw [Set.Finite.mem_toFinset]
  exact d_near.symm

def wall (C : G.ConnectedComponent) : Walls (V C) (H C) where
  S := P.scheme C
  D := P.D
  m := P.m
  rpos := P.hr
  Dpos := P.hd
  colored x := P.low x.val
  side := Subtype.val
  order _ _ := Iff.rfl
  proper h := h.property.2.1
  opp := bar
  opposite _ _ := Iff.rfl
  med := medianOp P.M
  majority := majority P.M
  ball := P.disk
  mem_ball := P.disk_mem
  cut := cuts P.M
  mem_cut _ _ _ := cut_iff P.M
  distance := cut_card P.M
  rank := crossbound P.M P.cub

/-- All scales are fixed before looking at a component. -/
def span : ℕ := 1000 * ((4*P.D+1)*P.r + (P.m+3)*P.r) * P.r
def R : ℕ := 10 * (P.D + 1) * P.span
def tol : ℝ := 1 / (100 * (P.span : ℝ))
def delta : ℝ := (P.r : ℝ) / P.span
def move : ℕ := P.D * (3 * P.span) + P.r

theorem tol_pos : 0 < P.tol := by
  have := P.hr
  unfold tol span
  positivity

abbrev Input := SimpleRows G P.R P.tol

variable (A : P.Input)

def support (x : V C) : Finset (V C) :=
  (A.bag x.val).attach.image (fun z => ⟨z.val,in_component x (A.reach _ _ z.property)⟩)

theorem support_mem (x z : V C) : z ∈ P.support A x ↔ z.val ∈ A.bag x.val := by
  constructor
  · intro h
    obtain ⟨a,_,e⟩ := mem_image.mp h
    exact (congrArg Subtype.val e : a.val = z.val) ▸ a.property
  · intro h
    exact mem_image.mpr ⟨⟨z.val,h⟩,mem_attach _ _,rfl⟩

theorem support_sum (x : V C) (f : X → ℝ) :
    ∑ z ∈ P.support A x, f z.val = ∑ z ∈ A.bag x.val, f z := by
  refine sum_bij (fun z _ => z.val) (fun _ hz => (P.support_mem A _ _).mp hz)
    (fun _ _ _ _ e => Subtype.ext e) ?_ (fun _ _ => rfl)
  intro z hz
  let a : V C := ⟨z,in_component x (A.reach _ _ hz)⟩
  exact ⟨a,(P.support_mem A _ _).mpr hz,rfl⟩

theorem side_sum (x : V C) (h : H C) :
    (P.wall C).cube.sideMass (P.support A x) (fun z => A.wt x.val z.val) h =
      mass (A.bag x.val) (A.wt x.val) (Subtype.val '' h.val) := by
  rw [mass, ← P.support_sum A x (fun z => if z ∈ Subtype.val '' h.val then A.wt x.val z else 0)]
  apply sum_congr rfl
  intro z _
  have e : z.val ∈ Subtype.val '' h.val ↔ z ∈ h.val :=
    Subtype.val_injective.mem_set_image
  change (if z ∈ h.val then A.wt x.val z.val else 0) = _
  simp only [e]

def data (C : G.ConnectedComponent) : (P.wall C).cube.Rows where
  support := P.support A
  wt x z := A.wt x.val z.val
  nonneg x z h := A.pos _ _ ((P.support_mem A x z).mp h)
  prob x := (P.support_sum A x _).trans (A.prob x.val)
  near := by
    intro x y e h
    rw [P.side_sum A x h,P.side_sum A y h]
    exact A.near _ _ (d_near.mp e) _

end Setup
end IUMedian
