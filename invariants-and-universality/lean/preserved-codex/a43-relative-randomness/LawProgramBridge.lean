import RR.ModelCubeAlternative
import ProofInterface
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Listing.Lottery
open Rounding Energy
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

theorem tape_program {F : Real M → M.obj} {b : Real M} (h : Assembly.TapeFailure F b)
    (o : Op M) :
    ∃ g W U G C E, FixedPoint (lawMap b o) g ∧ Coordinates (record g) ∧
      Below (Listing.graph b) (record g) ∧ OpenMass.Catalog W U ∧ law b U = record g ∧
      Field (fun x => (G x : Real M).v) ∧ (∀ x, Reads C x (G x)) ∧ Small E ∧
      (∀ x, ¬AllOpen E x → TLe b (name (record g) (reader M) x) ∧
        TLe x (name (record g) (reader M) x) ∧ F (name (record g) (reader M) x) = degree (G x) ∧
        TLe (name (record g) (reader M) x) (G x) ∧ ¬TLe (G x) (name (record g) (reader M) x) ∧
        ∀ r, TLe r (G x) → ¬MartinLof (name (record g) (reader M) x) r) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (G x) = degree (G y)) ∧ Assembly.TapeRun b W U E G ∧
      ∀ R, Assembly.Represented b W U R E G →
        ∃ f V n H, Brackets f ∧ Cube f ∧ Below (record f) R ∧ Below R (record f) ∧
          Defended o (record g) f listLength V ∧ firstLevel M ≤ n ∧
          (∀ h, H ≤ h → Missing (record g) f listLength V (firstLevel M) n h) ∧
          AllGrids o (record g) f (firstLevel M) n H := by
  obtain ⟨g,W,v,c,b₀,t,_⟩ := law_coding b o
  obtain ⟨U,q,G,C,E,j,k,l,z,w,u⟩ := h W
  have p := b₀ U q
  refine ⟨g,W,U,G,C,E,v,c,t,q,p,j,k,l,by rw [← p]; exact z,w,u,fun R s => ?_⟩
  obtain ⟨f,V,f₁,f₂,f₃,f₄,d,n,H,y,r⟩ := represented_missing v p s l
    (fun x a => ⟨(z x a).2.2.2.1,(z x a).2.2.2.2.2⟩) (lengthPC M)
  exact ⟨f,V,n,H,f₁,f₂,f₃,f₄,d,y,r,all_grids d r⟩

end RR.Internal.Cubical
