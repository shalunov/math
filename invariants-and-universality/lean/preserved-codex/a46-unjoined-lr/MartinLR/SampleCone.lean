import MartinLR.RankSample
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

/-- The actual measure and rank data at a fixed base. The quantifier
over table descriptions comes after the mark and closed sample piece. -/
def SamplesAt (F : Real M → M.obj) (o : Recovery.AddressOrder M)
    (β Δ : Real M → Real M) (i : N M) (x : Real M) :=
  ∀ f, F x = degree f →
    ∃ m P l k b, Recovery.MarkAt o.Lex x m ∧ ¬Thin (fun s => ¬OpenAt P 0 s) b ∧
      ∀ J : Weighted.Catalog x, J.count = orderLimit →
        Weighted.Piece P x f J l k (orderProcess β Δ m (lo (hi (lo i))))

theorem RankData.sample_cone (h : RankData F o L i u β Δ)
    (ad : AD M) (dc : DC M) (d : DegreeMap F) (g : OnCone (Raises F)) :
    OnCone (fun x => ∀ α : Real M → Real M,
      Recovery.Reader x α → Field (fun r => (α r).v) →
      (∀ r, degree (join x r) = degree (α r)) → SamplesAt F o (β ∘ α) (Δ ∘ α) i x) := by
  obtain ⟨w,c⟩ := h.closed
  obtain ⟨p,e⟩ := h.chosen.same
  obtain ⟨q,t⟩ := fair_adjoining ad dc d g
  refine ⟨join w (join p q),fun x l α y z v f a => ?_⟩
  have j := (join_r w _).trans l
  exact h.sample ad d a (t x ((join_r p _).trans j)) (Recovery.ec_mono c ((join_l _ _).trans l))
    y z (fun r => ((degree_eq _ _).mp (v r)).1)
    (fun r => (v r).trans (e _ (((join_l p _).trans j).trans
      ((join_l x r).trans ((degree_eq _ _).mp (v r)).1))))

theorem RankData.join_cone (h : RankData F o L i u β Δ)
    (ad : AD M) (dc : DC M) (d : DegreeMap F) (g : OnCone (Raises F)) :
    OnCone (fun x => SamplesAt F o (β ∘ join x) (Δ ∘ join x) i x) := by
  apply cone_map (h.sample_cone ad dc d g)
  intro x l
  apply l (join x) ((Recovery.Reader.fixed (TLe.refl x)).weave (Recovery.Reader.self x))
  · apply field_of_def
    exact fun w => (RV.const x).join w
  exact fun _ => rfl

theorem OrderedBranch.samples (h : OrderedBranch F k)
    (ad : AD M) (dc : DC M) (d : DegreeMap F) (g : OnCone (Raises F))
    (j : BiRegion M L) (q : ∀ b B, L b B → Coordinates B) (a : ∀ b, ∃ B, L b B) :
    ∃ i u β Δ, RankData F (suffixOrder k) L i u β Δ ∧
      OnCone (fun x => SamplesAt F (suffixOrder k) (β ∘ join x) (Δ ∘ join x) i x) := by
  obtain ⟨i,u,s⟩ := h.2.2.2.2 L j (fun b => by
    obtain ⟨B,w⟩ := a b
    exact ⟨B,q b B w,w⟩)
  obtain ⟨β,Δ,v⟩ := rank_fields j q s
  exact ⟨i,u,β,Δ,v,v.join_cone ad dc d g⟩

end MartinLR
