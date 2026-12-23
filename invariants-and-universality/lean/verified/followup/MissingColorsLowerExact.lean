module
public import MissingColorsScaleExact

@[expose] public section
universe u

namespace InvariantsUniversality.MissingColors
open Cardinal Ordinal Order Set
open scoped Cardinal

def ProjectionBounded {k : Cardinal.{u}} {I E : Type u} {X : I → Type u}
    (pi : (i : I) → E → X i) (w : E → Rank k) : Prop :=
  ∃ h : (i : I) → X i → Rank k, ∀ x, ∃ i, w x ≤ h i (pi i x)

def Reads {k : Cardinal.{u}} {I E : Type u} {X : I → Type u}
    (pi : (i : I) → E → X i) (F : (I → Label k) → Label k) (A : E → Label k) : Prop :=
  ∃ l : (i : I) → X i → Label k, ∀ x, F (fun i => l i (pi i x)) = A x

def Covers {k : Cardinal.{u}} {I E J : Type u} {X : I → Type u}
    (pi : (i : I) → E → X i) (F : J → (I → Label k) → Label k) : Prop :=
  ∀ A : E → Label k, ∃ j, Reads pi (F j) A

theorem exists_point_above_projection_bounds {k : Cardinal.{u}} {I E : Type u}
    {X : I → Type u} {pi : (i : I) → E → X i} {w : E → Rank k}
    (hw : ¬ ProjectionBounded pi w) (h : (i : I) → X i → Rank k) :
    ∃ x, ∀ i, h i (pi i x) < w x := by
  by_contra! no
  exact hw ⟨h, no⟩

noncomputable def rankAt {k : Cardinal.{u}} (s : LabelScale k) (a : Label k) : Rank k :=
  (s.covering a).choose

theorem le_rankAt_bound {k : Cardinal.{u}} (s : LabelScale k) (a : Label k) :
    a ≤ s.bound (rankAt s a) := (s.covering a).choose_spec

def restrictedStageImage {k : Cardinal.{u}} {I : Type u} (s : LabelScale k)
    (F : (I → Label k) → Label k) (j : Rank k) : Set (Label k) :=
  Set.range (fun l : I → Stage s j => F (fun i => (l i).val))

theorem restrictedStageImage_card_lt {k : Cardinal.{u}} (hk : k.IsSingular)
    {I : Type u} [Finite I] (s : LabelScale k) (F : (I → Label k) → Label k)
    (j : Rank k) : #(restrictedStageImage s F j) < k :=
  Cardinal.mk_range_le.trans_lt (stage_tuple_card_lt hk s j)

theorem decoder_omits_target {k : Cardinal.{u}} (hk : k.IsSingular)
    {I E : Type u} [Finite I] {X : I → Type u} {pi : (i : I) → E → X i}
    {w : E → Rank k} (hw : ¬ ProjectionBounded pi w) (F : (I → Label k) → Label k) :
    ∃ A : E → Label k, ¬ Reads pi F A := by
  classical
  obtain ⟨s⟩ := exists_labelScale k
  have miss (j : Rank k) : ∃ a : Label k, a ∉ restrictedStageImage s F j := by
    by_contra! no
    have huniv : restrictedStageImage s F j = Set.univ := Set.eq_univ_of_forall no
    have h := restrictedStageImage_card_lt hk s F j
    rw [huniv, Cardinal.mk_univ, label_card] at h
    exact h.false
  let color (j : Rank k) := (miss j).choose
  refine ⟨fun x => color (w x), ?_⟩
  rintro ⟨l, hl⟩
  obtain ⟨x, hx⟩ := exists_point_above_projection_bounds hw (fun i y => rankAt s (l i y))
  exact (miss (w x)).choose_spec
    ⟨fun i => ⟨l i (pi i x), (le_rankAt_bound s _).trans (s.monotone (hx i).le)⟩, hl x⟩

theorem bundle_small_cover {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    {I E J : Type u} [Nonempty I] {X : I → Type u} {pi : (i : I) → E → X i}
    (H : J → (I → Label k) → Label k) (hJ : #J ≤ k)
    (h : Covers pi H) : ∃ F : (I → Label k) → Label k, ∀ A, Reads pi F A := by
  classical
  let _ : Nonempty (Label k) := Cardinal.mk_ne_zero_iff.mp
    (by rw [label_card]; exact (aleph0_pos.trans_le hk).ne')
  let _ : Nonempty J := ⟨(h (fun _ => Classical.choice ‹Nonempty (Label k)›)).choose⟩
  let i₀ := Classical.choice ‹Nonempty I›
  have hprod : #(J × Label k) ≤ #(Label k) := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id, label_card]
    exact (mul_le_mul' hJ (le_refl k)).trans_eq (Cardinal.mul_eq_self hk)
  let enc := ((Cardinal.le_def _ _).mp hprod).some
  let dec := Function.invFun enc
  have hd (a : J × Label k) : dec (enc a) = a :=
    Function.leftInverse_invFun enc.injective a
  let F (l : I → Label k) : Label k :=
    H (dec (l i₀)).1 (fun i => (dec (l i)).2)
  refine ⟨F, ?_⟩
  intro A
  obtain ⟨j, l, hl⟩ := h A
  refine ⟨fun i y => enc (j, l i y), fun x => ?_⟩
  simpa [F, hd] using hl x

theorem no_small_decoder_cover {k : Cardinal.{u}} (hk : k.IsSingular)
    {I E J : Type u} [Finite I] [Nonempty I] {X : I → Type u}
    {pi : (i : I) → E → X i} {w : E → Rank k} (hw : ¬ ProjectionBounded pi w)
    (H : J → (I → Label k) → Label k) (h : Covers pi H) : k < #J := by
  by_contra! hJ
  obtain ⟨F, hF⟩ := bundle_small_cover hk.aleph0_le H hJ h
  obtain ⟨A, hA⟩ := decoder_omits_target hk hw F
  exact hA (hF A)

end InvariantsUniversality.MissingColors

#print axioms InvariantsUniversality.MissingColors.no_small_decoder_cover
