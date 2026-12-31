import MartinLR.MarkedPassage
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Regular present presentVarD Decided decidedD regular_decides
  Refines stable_decisions join_window)
universe u
variable {M : Model.{u}} {b B m r s t v x y : Real M} {d e g i j n q w : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Listing.Lottery.Shift
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
variable {F : Real M → M.obj} {f P Z₀ : Real M} {β Δ : Real M → Real M} 
open FirstJump.Majorants.Internal (pairPart seedPart pairD seedD pair_join seed_join
  pair_agree seed_agree split_join)

open RR.Internal.Reading FirstJump.Internal.Shifted

open FirstJump.Minima.Internal (EffectivelyClosed)
variable {L : Real M → Real M → Prop} {o : Recovery.AddressOrder M} {u : Real M → Real M}

variable {α : Real M → Real M}

open Hyp
variable {K : Real M} {k : Full K}

open FirstJump.Internal (Shared AboveJump)

/-- The order branch has actual closed positive pieces for the available
A.4.5 chart family and for any definable family with nonempty chart
sections. No finite approximation is inferred from these facts. -/
def OrderPieces (F : Real M → M.obj) {K : Real M} (k : Full K) :=
  OrderedBranch F k ∧
    (∃ E i u β Δ, Codes E ∧ RankData F (suffixOrder k) (sectionAt E) i u β Δ ∧
      OnCone (fun x => PassageAt F k (β ∘ join x) (Δ ∘ join x) i x)) ∧
    ∀ L, BiRegion M L → (∀ b B, L b B → Coordinates B) → (∀ b, ∃ B, L b B) →
      ∃ i u β Δ, RankData F (suffixOrder k) L i u β Δ ∧
        OnCone (fun x => PassageAt F k (β ∘ join x) (Δ ∘ join x) i x)

theorem OrderedBranch.pieces (h : OrderedBranch F k)
    (ad : AD M) (dc : DC M) (d : DegreeMap F) (g : OnCone (Raises F)) :
    OrderPieces F k := by
  obtain ⟨E,c⟩ := codes_exist M
  obtain ⟨i,u,β,Δ,v,p⟩ := h.passage ad dc d g (sectionD E) (section_coordinates E) (c.sections ad)
  exact ⟨h,⟨E,i,u,β,Δ,c,v,p⟩,fun _ a => h.passage ad dc d g a⟩

theorem through_pieces (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (b : FirstJump.Internal.Cofinal (BoundedAt HYP F)) :
    (OnCone (AboveJump F) ∧ FirstJump.Internal.Cofinal (Shared F)) ∨
      ∃ K, ∃ k : Full K, OnCone (BoundedAt (Upper K) F) ∧
        OnCone (fun x => ¬AboveJump F x) ∧ (ProjectedBranch F k ∨ OrderPieces F k) := by
  rcases integrated ad dc d g b with l|⟨K,k,w,p,z⟩
  · exact .inl l
  exact .inr ⟨K,k,w,p,z.imp_right fun h => h.pieces ad dc d g⟩

end MartinLR
