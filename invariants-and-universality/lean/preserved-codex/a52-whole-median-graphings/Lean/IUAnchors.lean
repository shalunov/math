import IUShiftBorel
import IUCompare
/-!
Measurable anchors use the same index at every occurrence of a vertex.
Only now apply the pointwise estimate for every choice of anchors.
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
variable [StandardBorelSpace X]

namespace Setup
variable (P : Setup G) (A : P.Input) {v w : Nodes G} {h k : Sides G}

variable (j : X → ℕ) {C : G.ConnectedComponent}

def mark (x : X) := P.B.atIndex (j x) x

def assigned (x : V C) := P.read x (j x.val)

theorem mark_m (m : Measurable j) : Measurable (P.mark j) := by
  have e : Measurable (fun z : X × ℕ => P.B.atIndex z.2 z.1) :=
    measurable_from_prod_countable_left P.B.index_meas
  exact e.comp (measurable_id.prodMk m)

variable (good : ∀ x, P.accepts A (j x) x)
include good

theorem coherent (C : G.ConnectedComponent) :
    (P.data A C).Anchors (P.assigned j) :=
  fun x => (P.accepts_iff A x _).mp (good x.val)

theorem mark_move (x : X) : Near G P.move x (P.mark j x) := by
  let u : V (G.connectedComponentMk x) := ⟨x,rfl⟩
  exact d_near.mp ((P.data A _).anchor_motion (P.coherent A j good _) u)

/-- The fiber relation lives on X. Its class-diameter bound is uniform
over the components, even when the input row supports are not. -/
theorem frozen_partition :
    Partition G (Cube.Rows.multiplicity P.D) P.r (P.move + P.move)
      (fun x y => P.mark j x = P.mark j y) := by
  refine ⟨⟨fun _ => rfl,Eq.symm,Eq.trans⟩,?_,?_⟩
  · intro x y e
    have b := P.mark_move A j good y
    rw [← e] at b
    exact near_add (P.mark_move A j good x) (near_symm b)
  intro x S sm sep
  let C := G.connectedComponentMk x
  let u : V C := ⟨x,rfl⟩
  let T := (P.disk u P.r).image (P.assigned j)
  have bound : T.card ≤ Cube.Rows.multiplicity P.D := by
    convert ((P.data A C).for_every_choice (P.coherent A j good C)).2 u using 2
    ext; simp only [T,mem_image]; rfl
    rfl
  have sub : S.image (P.mark j) ⊆ T.image Subtype.val := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    let v : V C := ⟨y,in_component u (near_reach (sm y hy))⟩
    have hv : v ∈ P.disk u P.r := (P.disk_mem _ _ _).mpr (d_near.mpr (sm y hy))
    exact mem_image.mpr ⟨P.assigned j v,mem_image_of_mem (P.assigned j) hv,rfl⟩
  have inj : Set.InjOn (P.mark j) S := fun y hy z hz => sep _ hy _ hz
  rw [← card_image_of_injOn inj]
  exact ((card_le_card sub).trans (card_image_le.trans bound)).trans (Nat.le_succ _)

omit good in
theorem result (P : Setup G) (A : P.Input) :
    ∃ E, BorelRel E ∧ Partition G (Cube.Rows.multiplicity P.D) P.r (P.move + P.move) E := by
  obtain ⟨j,mj,hj⟩ := chooseIndex (P.accepts_m A) (P.accept_exists A)
  have ma := P.mark_m j mj
  exact ⟨(fun x y => P.mark j x = P.mark j y),borel_equal.pull (ma.comp measurable_fst) (ma.comp measurable_snd),
    P.frozen_partition A j hj⟩

end Setup

variable {D : ℕ}

def SimpleAmenable (G : SimpleGraph X) :=
  ∀ R : ℕ, ∀ ε : ℝ, 0 < ε → Nonempty (SimpleRows G R ε)

theorem UAmenable.simple (B : BG G) (u : UAmenable G) : SimpleAmenable G := by
  intro R ε he
  obtain ⟨_,l⟩ := u R (ε/4) (by positivity)
  exact truncate_rows B l he

/-- First Borel dimension bound, independent of the degree and scale.
Using D+1 here allows isolated graphs and D=0 uniformly. -/
theorem finite_dimension (B : BG G) (bd : DegreeBound G) (M : Median G)
    (cub : CubeBound G D) (u : SimpleAmenable G) :
    BAsdimLE G (Cube.Rows.multiplicity (D+1)) := by
  intro r hr
  obtain ⟨m,c,mc,low,prop⟩ := palette B bd r
  let P : Setup G := ⟨B,M,D+1,Nat.succ_pos _,fun C I F f h => (cub C I F f h).trans
    (Nat.le_succ _),r,hr,m,c,mc,low,prop⟩
  obtain ⟨A⟩ := u P.R P.tol P.tol_pos
  exact ⟨_,P.result A⟩

theorem median_bound (B : BG G) (bd : DegreeBound G) (M : Median G)
    (cub : CubeBound G D) (u : UAmenable G) : BAsdimLE G D :=
  upgrade B (finite_dimension B bd M cub (u.simple B)) (localSharp M cub).ordinary

end IUMedian
