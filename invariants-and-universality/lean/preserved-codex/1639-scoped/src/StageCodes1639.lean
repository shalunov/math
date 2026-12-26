import Localization1639
import BooleanModels1639

/-! §16.3.9. Bounded-stage membership of arbitrary Boolean codes.
The same stage works for all bits of a real, the carrier subset and
the entire multiplication graph. Truth of all equations is transported
by the given complete homomorphisms. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU1631
namespace IU1639
universe u
abbrev Stage (κ : Cardinal.{u}) := Slot (Order.succ κ)
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {S : Stage κ → Type u} [∀ i, CompleteBooleanAlgebra (S i)]

theorem stage_values (hk : ℵ₀ ≤ κ)
    (hc : ∀ A : Set B, IsAntichainBV A → A.Countable)
    (e : ∀ i, CompleteLatticeHom (S i) B)
    (hm : Monotone fun i => Set.range (e i))
    (hd : ∀ z : B, z ≠ ⊥ → ∃ i, ∃ w : S i, e i w ≠ ⊥ ∧ e i w ≤ z)
    {X : Type u} (hx : #X ≤ κ) (F : X → B) :
    ∃ i, ∀ j ≥ i, ∃ G : X → S j, e j ∘ G = F := by
  have hj (i) (A : Set B) (ha : A ⊆ Set.range (e i)) : sSup A ∈ Set.range (e i) := by
    have eq : e i '' ((e i) ⁻¹' A) = A := Set.image_preimage_eq_of_subset ha
    exact ⟨sSup ((e i) ⁻¹' A), by rw [map_sSup, eq]⟩
  obtain ⟨i,hi⟩ := localize hk hc hm hj (by
    intro z hz
    obtain ⟨j,w,hw,hw'⟩ := hd z hz
    exact ⟨j,_,⟨w,rfl⟩,hw,hw'⟩) hx F
  refine ⟨i,fun j hij => ?_⟩
  choose G hG using hi j hij
  exact ⟨G,funext hG⟩

theorem stage_codes (hk : ℵ₀ ≤ κ)
    (hc : ∀ A : Set B, IsAntichainBV A → A.Countable)
    (e : ∀ i, CompleteLatticeHom (S i) B)
    (hm : Monotone fun i => Set.range (e i))
    (hd : ∀ z : B, z ≠ ⊥ → ∃ i, ∃ w : S i, e i w ≠ ⊥ ∧ e i w ≤ z)
    (R : ℕ → B) (D : Slot κ → B) (M : Slot κ × Slot κ × Slot κ → B) :
    ∃ i, ∀ j ≥ i, ∃ (r : ℕ → S j) (d : Slot κ → S j) (m : Slot κ × Slot κ × Slot κ → S j),
      e j ∘ r = R ∧ e j ∘ d = D ∧ e j ∘ m = M ∧
      e j (modelsTruth r d m) = modelsTruth R D M := by
  have hn : #(ULift.{u} ℕ) ≤ κ := by simpa using hk
  have hs : #(Slot κ) ≤ κ := (mk_ord_toType _).le
  have ht := slot_card_pair hk hs (slot_card_pair hk hs hs)
  obtain ⟨a,ha⟩ := stage_values hk hc e hm hd hn (fun n => R n.down)
  obtain ⟨b,hb⟩ := stage_values hk hc e hm hd hs D
  obtain ⟨c,hc'⟩ := stage_values hk hc e hm hd ht M
  refine ⟨max (max a b) c, fun j hj => ?_⟩
  obtain ⟨hj',hjc⟩ := max_le_iff.mp hj
  obtain ⟨hja,hjb⟩ := max_le_iff.mp hj'
  obtain ⟨r,hr⟩ := ha j hja
  obtain ⟨d,hd'⟩ := hb j hjb
  obtain ⟨m,hm'⟩ := hc' j hjc
  have hR : e j ∘ (fun n => r ⟨n⟩) = R := funext fun n => congrFun hr ⟨n⟩
  refine ⟨_,d,m,hR,hd',hm',?_⟩
  rw [map_modelsTruth, hR, hd', hm']
end IU1639
