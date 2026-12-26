import MBV.TailMenus
import MBV.TailExact
import MBV.TailAddresses
import MBV.TailPad

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1100000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum

/-- The menus and address choices available at one entry. The injection
family is fixed before the images are requested. The Boolean choice of an
injection is then common to the entire earlier entry. -/
def EntryMenus (P : Type u) [Preorder P] (θ b : Cardinal.{u}) : Prop :=
  (∀ X : Type u, #X ≤ b →
    (∃ M : DeltaCount.Stage b → X → PosetRO P, (∀ j, ShortMenu θ (M j)) ∧
      ∀ D : X → PosetRO P, ShortMenu θ D →
        (⨆ j, ⨅ y, (D y ⇨ M j y) ⊓ (M j y ⇨ D y)) = ⊤) ∧
    (∀ r, θ ≤ r → r ≤ b → MenuBank P X r b)) ∧
  ∀ a, θ ≤ a → a < b →
    ∃ e : DeltaCount.Stage b → DeltaCount.Stage a → DeltaCount.Stage b → PosetRO P,
      (∀ j, Functional (e j)) ∧
      (∀ j i k y, i ≠ k → Disjoint (e j i y) (e j k y)) ∧
      ∀ f : DeltaCount.Stage a → DeltaCount.Stage b → PosetRO P, Functional f →
        ∃ read : DeltaCount.Stage b → PosetRO P, (⨆ j, read j) = ⊤ ∧
          (∀ j k, j ≠ k → Disjoint (read j) (read k)) ∧
          ∃ g : DeltaCount.Stage a → DeltaCount.Stage a → PosetRO P, Functional g ∧
            ∀ j x i y, read j ⊓ g x i ⊓ e j i y ≤ f x y

/-- Pad the inclusion menus to injections, then read the single chosen
injection and the preimages of all requested images in its range. -/
theorem entry_menus {P : Type u} [Preorder P] {ρ b : Cardinal.{u}} {α : Ordinal.{u}}
    (hp : RegularProtection P) (he : ℵ_ α = ρ) (ht : b < ρ) (hi : α.card + ℵ₀ ≤ b)
    (hb : b.IsRegular)
    (fb : FunctionBank P (DeltaCount.Stage (α.card + ℵ₀)) (DeltaCount.Stage b) b) :
    EntryMenus P (α.card + ℵ₀) b := by
  constructor
  · intro X hx
    exact ⟨bank_exact ((self_le_add_left _ _).trans hi) fb hx,
      fun _ hθ hr => small_menu_bank hp he ht hθ hr fb X hx⟩
  · intro a ha hab
    obtain ⟨M,hm,cov⟩ := small_menu_bank hp he ht ha hab.le fb
      (DeltaCount.Stage b) (mk_ord_toType _).le
    choose e fe ie pad using fun j => menu_injection hp hb hab (hm j)
    refine ⟨e,fe,ie,?_⟩
    intro f ff
    apply injection_read e fe ie f ff
    have short : ShortMenu a (fun y => ⨆ i, f i y) := ⟨f,ff.2,fun _ => rfl⟩
    apply top_unique
    apply (cov _ short).ge.trans
    apply iSup_mono
    intro j
    apply iInf_mono
    intro y
    exact le_himp_iff.mpr ((le_himp_iff.mp le_rfl).trans (pad j y))

#print axioms EntryMenus
#print axioms entry_menus
end MixedBV
end
