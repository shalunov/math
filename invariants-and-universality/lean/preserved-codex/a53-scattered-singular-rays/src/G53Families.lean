import G53Cut
import G53Layers

/-! From the printed generator hypotheses on scattered families to
Borel finite families on the whole space or an invariant restriction. -/
noncomputable section
namespace G53
open Set Weiss

universe u
variable {X : Type u} [MulAction Γ X]

theorem P_inter (x : X) : Subtype.val '' P x = paths x ∩ singular := by
  ext r
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨h,p.property⟩
  · rintro ⟨h,e⟩
    exact ⟨⟨r,e⟩,h,rfl⟩

theorem P_scattered (x : X) : ScatteredSing (P x) ↔ Scattered (paths x ∩ singular) := by
  rw [ScatteredSing,P_inter]

theorem paths_countable_suffices (x : X) (h : (paths x).Countable) :
    Scattered (paths x ∩ singular) :=
  countable_scattered inter_subset_left (paths_closed x) h

theorem transport_all (R : X → Set Sing)
    (h : ∀ s, Gen s → ∀ x, R (s • x) = shift s '' R x) :
    ∀ g : Γ, ∀ x, Transport R g x := by
  apply generated
  · intro x p
    rw [one_smul,shift_one]
  · intro s hs g hg x p
    have t := (transport_iff ..).mpr (h s hs (g • x))
    rw [mul_smul,shift_mul,t,hg]

/-- Restrict a membership graph by intersecting its first coordinate with U. -/
def mask (U : Set X) (R : X → Set Sing) (x : X) : Set Sing := {p | x ∈ U ∧ p ∈ R x}

omit [MulAction Γ X] in
theorem mask_in {x : X} {U : Set X} (hx : x ∈ U) (R : X → Set Sing) :
    mask U R x = R x := by ext; simp [mask,hx]

omit [MulAction Γ X] in
theorem mask_out {x : X} {U : Set X} (hx : x ∉ U) (R : X → Set Sing) :
    mask U R x = ∅ := by ext; simp [mask,hx]

variable [MeasurableSpace X]

/-- The layers may contain additional points of the singular orbit. -/
def ScatteredCover (U : Set X) :=
  ∃ R : ℕ → X → Set Sing,
    (∀ i, MeasurableSet {z : X × Sing | z.1 ∈ U ∧ z.2 ∈ R i z.1}) ∧
    (∀ i s, Gen s → ∀ x ∈ U, R i (s • x) = shift s '' R i x) ∧
    (∀ i x, x ∈ U → ScatteredSing (R i x)) ∧
    (∀ x ∈ U, P x ⊆ ⋃ i, R i x)

theorem layers_of_cover (U : Set X) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U)
    (h : ScatteredCover U) : Layers (mask U P) := by
  obtain ⟨R,mb,cov,sc,incl⟩ := h
  refine ⟨fun i => mask U (R i),fun i => (family_iff _).mp (mb i),?_,?_,?_⟩
  · intro i
    apply transport_all
    intro s hs x
    by_cases hx : x ∈ U
    · rw [mask_in hx,mask_in (inv s x hx),cov i s hs x hx]
    · have out : s • x ∉ U := fun e => hx (by simpa using inv s⁻¹ _ e)
      rw [mask_out hx,mask_out out,image_empty]
  · intro i x
    change ScatteredSing (mask U (R i) x)
    by_cases hx : x ∈ U
    · rw [mask_in hx]
      exact sc i x hx
    · rw [mask_out hx,ScatteredSing,image_empty]
      exact fun _ sub ne => False.elim (not_nonempty_empty (ne.mono sub))
  · intro x p e
    obtain ⟨i,t⟩ := mem_iUnion.mp (incl x e.1 e.2)
    exact ⟨i,e.1,t⟩

variable [StandardBorelSpace X]

theorem one_layer (act : BorelAction Γ X) (U : Set X) (mbU : MeasurableSet U)
    (h : ∀ x ∈ U, Scattered (paths x ∩ singular)) : ScatteredCover U := by
  have graph : BorelFamily (P : X → Set Sing) := (family_iff _).mpr (P_borel act)
  exact ⟨fun _ => P,fun _ => (measurable_fst mbU).inter graph,
    fun _ s _ x _ => (transport_iff ..).mp (P_move s x),
    fun _ x hx => (P_scattered x).mpr (h x hx),
    fun _ _ _ hp => mem_iUnion.mpr ⟨0,hp⟩⟩

theorem cover_selection (U : Set X) (inv : ∀ (g : Γ) x, x ∈ U → g • x ∈ U)
    (h : ScatteredCover U) : ∃ A : ℕ → X → Set Sing, SelectionOn U A := by
  obtain ⟨A,fin,mb,cov,inc⟩ := layers_select _ (layers_of_cover U inv h)
  exact ⟨A,fin,fun n => (family_iff _).mpr (mb n),
    fun s _ x _ => ⟨0,fun n _ => (transport_iff ..).mp (cov n s x)⟩,
    fun x hx e => inc x pole ⟨hx,e⟩⟩

end G53
