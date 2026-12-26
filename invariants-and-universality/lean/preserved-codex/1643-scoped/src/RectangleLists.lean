import MissingColorsExact
import UnequalAxesExact

universe u v

namespace InvariantsUniversality.FixedMoving
open Cardinal Ordinal Order InvariantsUniversality.MissingColors
open InvariantsUniversality.UnequalAxes InvariantsUniversality.OmittedGraph

abbrev Side := ULift.{u} Bool
abbrev leftSide : Side.{u} := ⟨false⟩
abbrev rightSide : Side.{u} := ⟨true⟩

def axes (R C : Type u) : Side.{u} → Type u
  | ⟨false⟩ => R
  | ⟨true⟩ => C

/-- Lists of ordinary square decoders with arbitrary, separate guest maps.
The selected decoder may depend on the whole target. -/
def ListCovers (R : Type v) (C : Type u) {k : Cardinal.{u}} {J : Type u}
    (D : J → Label k × Label k → Label k) : Prop :=
  ∀ A : R → C → Label k, ∃ j : J, ∃ a : R → Label k, ∃ b : C → Label k,
    ∀ x y, D j (a x, b y) = A x y

def ExactList (k : Cardinal.{u}) (R : Type v) (C : Type u) (q : Cardinal.{u}) : Prop :=
  (∃ (J : Type u) (D : J → Label k × Label k → Label k), #J = q ∧ ListCovers R C D) ∧
  ∀ (J : Type u) (D : J → Label k × Label k → Label k), ListCovers R C D → q ≤ #J

/-- Transport a whole indexed cover without changing its index type. -/
theorem from_indexed {R C J : Type u} {k : Cardinal.{u}}
    (F : J → (Side.{u} → Label k) → Label k)
    (h : Covers (projections (axes R C)) F) :
    ∃ D : J → Label k × Label k → Label k, ListCovers R C D := by
  let pair (p : Label k × Label k) : Side.{u} → Label k
    | ⟨false⟩ => p.1
    | ⟨true⟩ => p.2
  refine ⟨fun j p => F j (pair p), fun A => ?_⟩
  obtain ⟨j, l, hl⟩ := h (fun x => A (x leftSide) (x rightSide))
  refine ⟨j, l leftSide, l rightSide, fun x y => ?_⟩
  let t : Tuple (axes R C)
    | ⟨false⟩ => x
    | ⟨true⟩ => y
  have e : pair (l leftSide x, l rightSide y) = fun i => l i (projections (axes R C) i t) := by
    funext i
    rcases i with ⟨_|_⟩ <;> rfl
  exact (congrArg (F j) e).trans (hl t)

/-- Preserve every competing list as well, so the lower bound is literal. -/
theorem to_indexed {R C J : Type u} {k : Cardinal.{u}}
    (D : J → Label k × Label k → Label k) (h : ListCovers R C D) :
    Covers (projections (axes R C)) (fun j p => D j (p leftSide, p rightSide)) := by
  let tuple (x : R) (y : C) : Tuple (axes R C)
    | ⟨false⟩ => x
    | ⟨true⟩ => y
  intro A
  obtain ⟨j, a, b, hab⟩ := h (fun x y => A (tuple x y))
  let l : (i : Side.{u}) → axes R C i → Label k
    | ⟨false⟩ => a
    | ⟨true⟩ => b
  refine ⟨j, l, fun z => ?_⟩
  have e : tuple (z leftSide) (z rightSide) = z := by
    funext i
    rcases i with ⟨_|_⟩ <;> rfl
  exact (hab (z leftSide) (z rightSide)).trans (congrArg A e)

theorem literal_list {R C : Type u} {k q : Cardinal.{u}}
    (h : ExactDecoderNumber (k := k) (projections (axes R C)) q) :
    ExactList k R C q := by
  obtain ⟨⟨J, F, hJ, hf⟩, lower⟩ := h
  obtain ⟨D, hD⟩ := from_indexed F hf
  exact ⟨⟨J, D, hJ, hD⟩, fun T d hd => lower T _ (to_indexed d hd)⟩

/-- Drop the auxiliary universe lift from the countable row type. Both
directions leave the decoder family itself unchanged. -/
theorem unlift_rows {C : Type u} {k q : Cardinal.{u}}
    (h : ExactList k (ULift.{u} ℕ) C q) : ExactList k ℕ C q := by
  obtain ⟨⟨J, D, hJ, cover⟩, lower⟩ := h
  constructor
  · refine ⟨J, D, hJ, fun A => ?_⟩
    obtain ⟨j, a, b, read⟩ := cover (fun n => A n.down)
    exact ⟨j, fun n => a ⟨n⟩, b, fun n => read ⟨n⟩⟩
  · intro I F hF
    apply lower I F
    intro A
    obtain ⟨i, a, b, read⟩ := hF (fun n => A ⟨n⟩)
    exact ⟨i, fun n => a n.down, b, fun n => read n.down⟩

/-- The missing-colors bound also excludes any list of at most κ decoders on
the same successor square. Use the published rank witness at the exact radius. -/
theorem radius_list_lower {k : Cardinal.{u}} (hk : k.IsSingular)
    (J : Type u) (D : J → Label k × Label k → Label k)
    (hD : ListCovers (Label (succ k.ord.cof)) (Label (succ k.ord.cof)) D) : k < #J := by
  let R := Label (succ k.ord.cof)
  have hr : #R = succ k.ord.cof := label_card _
  have hR : #R ≤ k := hr.trans_le (succ_le_of_lt hk.cof_ord_lt)
  have hne : Nonempty R := mk_ne_zero_iff.mp (by
    rw [hr]
    exact (aleph0_pos.trans_le ((cof_infinite hk).trans (le_succ _))).ne')
  have hX (i : Side.{u}) : Nonempty (axes R R i) := by rcases i with ⟨_|_⟩ <;> exact hne
  have hsize (i : Side.{u}) : #(axes R R i) ≤ k := by rcases i with ⟨_|_⟩ <;> exact hR
  obtain ⟨w, hw⟩ := exists_unbounded_singular_square_rank (cof_infinite hk)
  have unbounded := lift_two_axes_obstruction hk (a := leftSide) (b := rightSide)
    (by decide) hX (w₂ := w) hw
  exact (missing_colors_gt hk (coordinate_projections_separate (axes R R))
    (coordinate_used_values_bound hsize) unbounded).2 J _ (to_indexed D hD)

/-- Specialize the public marked-axis theorem to two infinite axes. -/
theorem indexed_pair {k : Cardinal.{u}} (hk : k.IsSingular) (hs : k.IsStrongLimit)
    {R C : Type u} (hr : ℵ₀ ≤ #R) (hc : #R ≤ #C) (ht : #C ≤ k) :
    ExactDecoderNumber (k := k) (projections (axes R C)) (axisCoverNumber k #R #C) := by
  have hi (i : Side.{u}) : ℵ₀ ≤ #(axes R C i) := by
    rcases i with ⟨_|_⟩
    · exact hr
    · exact hr.trans hc
  have hlast (i : Side.{u}) : #(axes R C i) ≤ #C := by
    rcases i with ⟨_|_⟩
    · exact hc
    · exact le_rfl
  have hrows (i : Other (rightSide.{u})) : #(axes R C i.val) ≤ #R := by
    rcases i with ⟨⟨_|_⟩, h⟩
    · exact le_rfl
    · exact (h rfl).elim
  exact unequal_axes_marked hk hs rightSide leftSide (by decide) hi hlast hrows ht

end InvariantsUniversality.FixedMoving
