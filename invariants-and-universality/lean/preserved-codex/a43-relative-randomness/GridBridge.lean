import RR.ModelExtraction
import ProofInterface
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Assembly
universe u
variable {M : Model.{u}}
open Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

/-- Eliminate the represented alternative at the tape chosen before
selection. The forward enumeration alternative is left to the walk. -/
theorem tape_without_represented {F : Real M → M.obj} {b : Real M} (t : TapeFailure F b) :
    ∃ W U, OpenMass.Catalog W U ∧
      let a := name (law b U) (reader M)
      ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
        (∀ x, Reads C x (g x)) ∧ Small E ∧
        (∀ x, ¬AllOpen E x → TLe b (a x) ∧ TLe x (a x) ∧ F (a x) = degree (g x) ∧
          TLe (a x) (g x) ∧ ¬TLe (g x) (a x) ∧ ∀ r, TLe r (g x) → ¬MartinLof (a x) r) ∧
        (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
          degree (g x) = degree (g y)) ∧ TapeRun b W U E g ∧ ∀ R, ¬Represented b W U R E g := by
  obtain ⟨W,h⟩ := Cubical.tape_choice b
  obtain ⟨U,c,g,C,E,l,q,s,j,k,v⟩ := t W
  refine ⟨W,U,c,g,C,E,l,q,s,j,k,v,fun R e => ?_⟩
  obtain ⟨x,r,y,z,w⟩ := h U c g E R s (fun x t => (j x t).2.2.2.1) e
  exact (j _ y).2.2.2.2.2 _ z w

end RR.Internal.Assembly
