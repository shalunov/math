import Mathlib.SetTheory.Cardinal.Regular

/-! §16.3.1, lines 3117–3131. A label occurs in any number of slots.
It has a single domain and a single function on that domain. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1631
open Cardinal
universe u

structure System where
  decoder : Type u
  label : Type u
  site : decoder → Type u
  domain : label → Type u
  slot : decoder → Type u
  used : ∀ d, Nonempty (slot d)
  owner : ∀ d, slot d → label
  project : ∀ d i, site d → domain (owner d i)

abbrev Color (κ : Cardinal.{u}) := κ.ord.ToType

theorem colorNonempty {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : Nonempty (Color κ) :=
  mk_ne_zero_iff.mp (by rw [mk_ord_toType]; exact (aleph0_pos.trans_le hκ).ne')

def zeroColor {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : Color κ :=
  Ordinal.ToType.mk (⟨0, lt_ord.mpr (by rw [Ordinal.card_zero]; exact aleph0_pos.trans_le hκ)⟩)

namespace System
variable (S : System.{u})
abbrev Entry := (d : S.decoder) × S.site d
abbrev Key := (l : S.label) × S.domain l
abbrev Target (κ : Cardinal.{u}) := S.Entry → Color κ
abbrev Labels (κ : Cardinal.{u}) := S.Key → Color κ
abbrev Rules (κ : Cardinal.{u}) := (d : S.decoder) → (S.slot d → Color κ) → Color κ

def key (x : S.Entry) (i : S.slot x.1) : S.Key :=
  ⟨S.owner x.1 i, S.project x.1 i x.2⟩

variable {S} {κ : Cardinal.{u}}
def realizes (F : S.Rules κ) (a : S.Target κ) (f : S.Labels κ) : Prop :=
  ∀ x, a x = F x.1 (fun i => f (S.key x i))

def represents (F : S.Rules κ) (a : S.Target κ) : Prop :=
  ∃ f, realizes F a f

def covers {J : Type u} (L : J → S.Rules κ) : Prop :=
  ∀ a, ∃ j, represents (L j) a

def ground (S : System.{u}) (κ : Cardinal.{u}) (τ : Ordinal.{u}) : Prop :=
  ∃ L : τ.ToType → S.Rules κ, covers L

def impossible (S : System.{u}) (κ : Cardinal.{u}) : Prop :=
  ∃ a : S.Target κ, ∀ F, ¬ represents F a

theorem reindex {J : Type u} {L : J → S.Rules κ} (hL : covers L)
    {μ : Cardinal.{u}} (h : #J = μ) : S.ground κ μ.ord := by
  obtain ⟨e⟩ := Cardinal.eq.mp (h.trans (mk_ord_toType μ).symm)
  refine ⟨L ∘ e.symm, fun a => ?_⟩
  obtain ⟨j, hj⟩ := hL a
  exact ⟨e j, by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hj⟩

theorem ground_card {τ : Ordinal.{u}} (h : S.ground κ τ) :
    S.ground κ τ.card.ord := by
  obtain ⟨_, hL⟩ := h
  exact reindex hL (mk_toType τ)

theorem impossible_iff : S.impossible κ ↔ ¬ ∃ μ : Cardinal.{u}, S.ground κ μ.ord := by
  classical
  constructor
  · rintro ⟨a,ha⟩ ⟨μ,L,hL⟩
    obtain ⟨j,hj⟩ := hL a
    exact ha (L j) hj
  · intro h
    by_contra h'
    unfold impossible at h'
    push Not at h'
    exact h ⟨#(S.Rules κ), reindex (L := id) h' rfl⟩

/-- The tag occupies every label, so the same tag is recovered at every decoder,
even for arbitrary sharing and infinite arity. -/
theorem tag {J : Type u} {L : J → S.Rules κ} (hκ : ℵ₀ ≤ κ)
    (hL : covers L) (hJ : #J ≤ κ) : S.ground κ (1 : Cardinal.{u}).ord := by
  classical
  have : Nonempty J := by
    obtain ⟨j,_⟩ := hL (fun _ => zeroColor hκ)
    exact ⟨j⟩
  have : Nonempty (Color κ) := colorNonempty hκ
  have hsize : #(J × Color κ) ≤ #(Color κ) := by
    rw [mk_prod, lift_id, lift_id, mk_ord_toType]
    exact (mul_le_mul' hJ le_rfl).trans_eq (mul_eq_self hκ)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hsize
  let r := Function.invFun e
  have hr : ∀ z, r (e z) = z := Function.leftInverse_invFun e.injective
  let F : S.Rules κ := fun d t =>
    L (r (t (S.used d).some)).1 d (fun i => (r (t i)).2)
  refine reindex (L := fun _ : PUnit.{u+1} => F) ?_ mk_punit
  intro a
  obtain ⟨j,f,hf⟩ := hL a
  refine ⟨PUnit.unit, fun k => e (j, f k), fun x => ?_⟩
  simpa only [F, hr] using hf x

def number (C : Ordinal.{u} → Prop) : WithTop Cardinal.{u} := by
  classical
  exact if _h : ∃ μ : Cardinal.{u}, C μ.ord then
    ↑(sInf {μ : Cardinal.{u} | C μ.ord}) else ⊤

def v (S : System.{u}) (κ : Cardinal.{u}) : WithTop Cardinal.{u} :=
  number (S.ground κ)

theorem v_top : S.v κ = ⊤ ↔ S.impossible κ := by
  classical
  rw [impossible_iff]
  unfold v number
  split
  · rename_i h
    exact iff_of_false WithTop.coe_ne_top (not_not.mpr h)
  · rename_i h
    exact iff_of_true rfl h

theorem v_spec {μ : Cardinal.{u}} (hv : S.v κ = ↑μ) :
    S.ground κ μ.ord ∧ ∀ τ : Ordinal.{u}, τ < μ.ord → ¬ S.ground κ τ := by
  classical
  unfold v number at hv
  split at hv
  · rename_i h
    have e := WithTop.coe_injective hv
    subst μ
    exact ⟨csInf_mem (s := {ν : Cardinal.{u} | S.ground κ ν.ord}) h,
      fun _ hτ ht => (lt_ord.mp hτ).not_ge (csInf_le' (ground_card ht))⟩
  · exact (WithTop.coe_ne_top hv.symm).elim

theorem v_gap (hκ : ℵ₀ ≤ κ) {μ : Cardinal.{u}} (hv : S.v κ = ↑μ) :
    μ = 1 ∨ κ < μ := by
  obtain ⟨⟨L,hL⟩,hmin⟩ := v_spec hv
  obtain ⟨j,_⟩ := hL (fun _ => zeroColor hκ)
  have hpos : 1 ≤ μ := Cardinal.one_le_iff_ne_zero.mpr (by
    rw [← mk_ord_toType μ]
    exact mk_ne_zero_iff.mpr ⟨j⟩)
  rcases lt_or_ge κ μ with h|h
  · exact Or.inr h
  left
  exact le_antisymm (le_of_not_gt fun hlt => hmin _ (Cardinal.ord_lt_ord.mpr hlt)
    (tag hκ hL ((mk_ord_toType μ).le.trans h))) hpos

end System
end IU1631
