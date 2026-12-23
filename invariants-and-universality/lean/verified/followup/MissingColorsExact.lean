module
public import MissingColorsPrefixExact

@[expose] public section
universe u

namespace InvariantsUniversality.MissingColors
open Cardinal Ordinal Order Set
open scoped Cardinal

def JointlySeparate {I E : Type u} {X : I → Type u} (pi : (i : I) → E → X i) : Prop :=
  Function.Injective (fun x i => pi i x)

def UsedProjectionsAtMost {I E : Type u} {X : I → Type u}
    (pi : (i : I) → E → X i) (k : Cardinal.{u}) : Prop :=
  ∀ i, #(Set.range (pi i)) ≤ k

/-- Having a list of the indicated cardinality and no strictly smaller
receiving list, with full independent labels on the specified projections. -/
def ExactDecoderNumber {k : Cardinal.{u}} {I E : Type u} {X : I → Type u}
    (pi : (i : I) → E → X i) (q : Cardinal.{u}) : Prop :=
  (∃ (J : Type u) (F : J → (I → Label k) → Label k), #J = q ∧ Covers pi F) ∧
  ∀ (J : Type u) (F : J → (I → Label k) → Label k), Covers pi F → q ≤ #J

theorem every_target_individually_readable {k : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    {I E : Type u} {X : I → Type u} {pi : (i : I) → E → X i}
    (hpi : JointlySeparate pi) (hu : UsedProjectionsAtMost pi k) (A : E → Label k) :
    ∃ F, Reads pi F A := by
  classical
  let _ : Nonempty (Label k) := Cardinal.mk_ne_zero_iff.mp
    (by rw [label_card]; exact (aleph0_pos.trans_le hk).ne')
  have hslot (i : I) : Nonempty (Set.range (pi i) ↪ Label k) :=
    (Cardinal.le_def _ _).mp ((hu i).trans (label_card k).symm.le)
  let slot (i : I) := (hslot i).some
  let other := Classical.choice ‹Nonempty (Label k)›
  let l (i : I) (y : X i) : Label k :=
    if hy : y ∈ Set.range (pi i) then slot i ⟨y, hy⟩ else other
  let e (x : E) : I → Label k := fun i => l i (pi i x)
  have hinj : Function.Injective e := by
    intro x y h
    apply hpi
    funext i
    have hh := congrFun h i
    change l i (pi i x) = l i (pi i y) at hh
    rw [show l i (pi i x) = slot i ⟨pi i x, ⟨x, rfl⟩⟩ from dite_eq_left ⟨x, rfl⟩,
      show l i (pi i y) = slot i ⟨pi i y, ⟨y, rfl⟩⟩ from dite_eq_left ⟨y, rfl⟩] at hh
    exact congrArg Subtype.val ((slot i).injective hh)
  let F (p : I → Label k) :=
    if h : ∃ x, e x = p then A h.choose else other
  refine ⟨F, l, fun x => ?_⟩
  change F (e x) = A x
  have hx : ∃ y, e y = e x := ⟨x, rfl⟩
  rw [show F (e x) = A hx.choose from dite_eq_left hx]
  exact congrArg A (hinj hx.choose_spec)

theorem missing_colors_gt {k : Cardinal.{u}} (hk : k.IsSingular)
    {I E : Type u} [Finite I] [Nonempty I] {X : I → Type u}
    {pi : (i : I) → E → X i} {w : E → Rank k}
    (hpi : JointlySeparate pi) (hu : UsedProjectionsAtMost pi k) (hw : ¬ ProjectionBounded pi w) :
    (∃ (J : Type u) (F : J → (I → Label k) → Label k), Covers pi F) ∧
    (∀ (J : Type u) (F : J → (I → Label k) → Label k), Covers pi F → k < #J) := by
  classical
  let chosen (A : E → Label k) := every_target_individually_readable hk.aleph0_le hpi hu A
  exact ⟨⟨E → Label k, fun A => (chosen A).choose, fun A => ⟨A, (chosen A).choose_spec⟩⟩,
    fun _ => no_small_decoder_cover hk hw⟩

theorem strongLimit_covers_at_least_power {k : Cardinal.{u}} (hk : k.IsSingular)
    (hS : k.IsStrongLimit) {I E J : Type u} [Finite I] [Nonempty I] {X : I → Type u}
    {pi : (i : I) → E → X i} {w : E → Rank k}
    (hw : ¬ ProjectionBounded pi w) (F : J → (I → Label k) → Label k) (h : Covers pi F) :
    (2 ^ k : Cardinal.{u}) ≤ #J := by
  classical
  obtain ⟨s⟩ := exists_labelScale k
  let Branches (j : J) := {b : Set (Label k) // Reads pi (F j) (prefixTarget hS s w b)}
  let get (b : Set (Label k)) := h (prefixTarget hS s w b)
  let q (b : Set (Label k)) : Σ j, Branches j := ⟨(get b).choose, ⟨b, (get b).choose_spec⟩⟩
  have hq : Function.Injective q :=
    fun _ _ he => congrArg (fun p : Σ j, Branches j => p.2.val) he
  have h₁ := Cardinal.mk_le_of_injective hq
  rw [Cardinal.mk_set, label_card, Cardinal.mk_sigma] at h₁
  have h₂ : ⨆ j : J, #(Branches j) ≤ k :=
    ciSup_le' (fun j => branches_per_decoder_le hk hS hw s (F j))
  have h₃ : (2 ^ k : Cardinal.{u}) ≤ #J * k :=
    h₁.trans ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' (le_refl _) h₂))
  have hJ := no_small_decoder_cover hk hw F h
  rwa [Cardinal.mul_eq_left (hk.aleph0_le.trans hJ.le) hJ.le
    (aleph0_pos.trans_le hk.aleph0_le).ne'] at h₃

theorem missing_colors_exact_at_strong_limit {k : Cardinal.{u}} (hk : k.IsSingular)
    (hS : k.IsStrongLimit) {I E : Type u} [Finite I] [Nonempty I] {X : I → Type u}
    {pi : (i : I) → E → X i} {w : E → Rank k}
    (hpi : JointlySeparate pi) (hu : UsedProjectionsAtMost pi k) (hw : ¬ ProjectionBounded pi w)
    (he : #E ≤ k) : ExactDecoderNumber (k := k) pi (2 ^ k) := by
  classical
  let cert (A : E → Label k) := every_target_individually_readable hk.aleph0_le hpi hu A
  let F (A : E → Label k) := (cert A).choose
  have cover : Covers pi F := fun A => ⟨A, (cert A).choose_spec⟩
  refine ⟨⟨E → Label k, F, ?_, cover⟩, fun _ => strongLimit_covers_at_least_power hk hS hw⟩
  apply le_antisymm _ (strongLimit_covers_at_least_power hk hS hw F cover)
  rw [Cardinal.mk_arrow, label_card]
  simp only [Cardinal.lift_id]
  exact (Cardinal.power_le_power_left (aleph0_pos.trans_le hk.aleph0_le).ne' he).trans_eq
    (Cardinal.power_self_eq hk.aleph0_le)

end InvariantsUniversality.MissingColors

#print axioms InvariantsUniversality.MissingColors.missing_colors_gt
#print axioms InvariantsUniversality.MissingColors.missing_colors_exact_at_strong_limit
