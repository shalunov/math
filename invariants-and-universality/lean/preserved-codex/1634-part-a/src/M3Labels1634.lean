import Faces1634
import Product1634
import Cohen1634

/-! The first order is countably closed and the second is constant
finite Cohen forcing. Their product presents the two stages. Every
product-valued entry is split before the face theorem in M₂ is used. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order IU1631 IU1632 EastonGround
universe u
variable {κ : Cardinal.{u}} {n : ℕ}

abbrev M3 : Type u := M2.{u} × Add K3.{u}
abbrev ProductRO (κ : Cardinal.{u}) := PosetRO (M2 × Add κ)
abbrev ProductColor (κ : Cardinal.{u}) := Index (ProductRO κ) (C κ)

theorem productFaces (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) (h : U κ n) :
    ∃ F : (Fin (n+1) → C κ) → ProductColor κ,
      ∀ A : (Fin (n+1) → C κ) → ProductColor κ,
        ∃ L : Fin (n+1) → (Fin n → C κ) → ProductColor κ,
          ∀ (x z : Fin (n+1) → C κ) (p : ProductRO κ),
            (∀ i, p ≤ (L i (i.removeNth x)).piece (z i)) →
              ∀ c, p ⊓ (F z).piece c ≤ (A x).piece c := by
  obtain ⟨G,hG⟩ := h
  let e := codes (add_transfer hκ hp).count
  refine ⟨fun z => rightIndex M2 (e (G z)), fun A => ?_⟩
  choose v hv using fun x => splitProduct m2Closed (add_ccc κ) (A x)
  obtain ⟨l,hl⟩ := hG (fun x => pushPart (v x) e.symm)
  refine ⟨fun i t => leftIndex (Add κ) (l i t), fun x z p hL c => ?_⟩
  let q := ⨅ i, (l i (i.removeNth x)).piece (z i)
  have hq : p ≤ leftLift (Add κ) q := by
    unfold q
    rw [leftLift_iInf]
    exact le_iInf hL
  have hq' : q ≤ (v x).piece (e (G z)) := by
    refine (hl x z q (fun i => iInf_le _ i)).trans (pushBound _ _ _ ?_)
    intro i hi
    rw [← hi, e.apply_symm_apply]
  exact (inf_le_inf_right _ (hq.trans (leftLift_mono _ hq'))).trans (hv x (e (G z)) c)

end IU1634
#print axioms IU1634.productFaces
