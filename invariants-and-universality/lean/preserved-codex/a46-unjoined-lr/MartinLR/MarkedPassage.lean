import MartinLR.SampleCone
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

/-- Data obtained for a single successful tape. There is no grid,
transcript or terminal contradiction asserted by this definition. -/
structure MarkedWitness (F : Real M → M.obj) (K x f m P : Real M)
    (J : Weighted.Catalog x) (l : N M) (r y a : Real M) : Prop where
  input : Weighted.InputWitness F P x f m J l r y
  suffix : Marks.RandomMark (join x r) (bits K) m
  hierarchy : degree (join (join x r) m) = degree (Hyp.hierarchy K (join x r))
  cut : ∀ k, degree (join (join x r) (Hyp.lower K m k)) =
    degree (join (join x r) (Hyp.lower K (columns K (join x r)) k))
  minimum : Minimum (join x r) a
  retained : MartinLof (join f r) a

theorem mark_witness {J : Weighted.Catalog x}
    (k : Full K) (p : TLe K x) (u : Preserves F (join x r))
    (z : Recovery.MarkAt (suffixOrder k).Lex x m)
    (w : Weighted.InputWitness F P x f m J e r y) :
    ∃ a, MarkedWitness F K x f m P J e r y a := by
  obtain ⟨_,H,c,t⟩ := z
  have g := (address_mark (x:=join x r) (a:=m) (bits_full k)).mp
    ⟨w.selected.retains,H,Recovery.ec_mono c (join_l x r),t⟩
  obtain ⟨h,l⟩ := Wang.mark_hierarchy k (p.trans (join_l x r)) g
  obtain ⟨a,q⟩ := minimum_exists (join x r)
  exact ⟨a,w,g,h,l,q,u _ w.selected.adjoining _ q⟩

def PassageAt (F : Real M → M.obj) {K : Real M} (k : Full K)
    (β Δ : Real M → Real M) (i : N M) (x : Real M) :=
  ∀ f, F x = degree f → ∃ m P l c b,
    Recovery.MarkAt (suffixOrder k).Lex x m ∧ ¬Thin (fun s => ¬OpenAt P 0 s) b ∧
    ∀ J : Weighted.Catalog x, J.count = orderLimit →
      Weighted.Piece P x f J l c (orderProcess β Δ m (lo (hi (lo i)))) ∧
      (Weighted.Approximated P J m (orderProcess β Δ m (lo (hi (lo i)))) →
        ∃ r y a, MarkedWitness F K x f m P J l r y a)

theorem RankData.passage (h : RankData F (suffixOrder k) L i u β Δ)
    (ad : AD M) (dc : DC M) (d : DegreeMap F) (g : OnCone (Raises F))
    (p : OnCone (Preserves F)) :
    OnCone (fun x => ∀ α : Real M → Real M, Recovery.Reader x α → Field (fun r => (α r).v) →
      (∀ r, degree (join x r) = degree (α r)) → PassageAt F k (β ∘ α) (Δ ∘ α) i x) := by
  obtain ⟨w,b⟩ := Weighted.input_tape ad dc d g
  obtain ⟨v,a⟩ := p
  obtain ⟨z,h₀⟩ := h.sample_cone ad dc d g
  refine ⟨join (join K v) (join z w),fun x q α h₁ h₂ h₃ f e => ?_⟩
  have l := (join_l _ _).trans q
  have j := (join_r _ _).trans q
  obtain ⟨m,P,i₀,c,t,u₀,t₀,y⟩ := h₀ _ ((join_l _ _).trans j) α h₁ h₂ h₃ f e
  refine ⟨m,P,i₀,c,t,u₀,t₀,fun J v₀ => ⟨y J v₀,fun s => ?_⟩⟩
  obtain ⟨r,D,w⟩ := b x ((join_r _ _).trans j) _ _ _ _ _ _ _ _ e u₀.1 (y J v₀) s t₀
  exact ⟨r,D,mark_witness k ((join_l _ _).trans l)
    (a _ (((join_r _ _).trans l).trans (join_l _ _))) u₀ w⟩

theorem OrderedBranch.passage (h : OrderedBranch F k)
    (ad : AD M) (dc : DC M) (d : DegreeMap F) (g : OnCone (Raises F))
    (j : BiRegion M L) (q : ∀ b B, L b B → Coordinates B) (a : ∀ b, ∃ B, L b B) :
    ∃ i u β Δ, RankData F (suffixOrder k) L i u β Δ ∧
      OnCone (fun x => PassageAt F k (β ∘ join x) (Δ ∘ join x) i x) := by
  obtain ⟨i,u,β,Δ,v,_⟩ := h.samples ad dc d g j q a
  refine ⟨i,u,β,Δ,v,cone_map (v.passage ad dc d g h.1) ?_⟩
  intro x b
  apply b (join x) ((Recovery.Reader.fixed (TLe.refl x)).weave (Recovery.Reader.self x))
  · apply field_of_def
    exact fun z => (RV.const x).join z
  exact fun _ => rfl

end MartinLR
