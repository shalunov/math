import MartinLR.NearMass
import MartinLR.Integrated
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

/-! The two decoded fields are uniquely determined by their presentation.
There is no selector of representatives of the degree map. -/

structure RankData (F : Real M → M.obj) (o : Recovery.AddressOrder M)
    (L : Real M → Real M → Prop) (i : N M) (u β Δ : Real M → Real M) : Prop where
  chosen : Selected (InCollection F (AdmissibleRank o L) i) u
  bases : Field (fun y => (β y).v)
  charts : Field (fun y => (Δ y).v)
  valid : OpenChart β Δ
  member : ∀ y, L (β y) (Δ y)
  point : ∀ y, ∃ t m v, u y = present (β y) (Δ y) t ∧ F (u y) = degree v ∧
    Pooled o (β y) (Δ y) m ∧ RankCondition (β y) (Δ y) m t v i

theorem rank_fields (a : BiRegion M L) (q : ∀ b B, L b B → Coordinates B)
    (d : Selected (InCollection F (AdmissibleRank o L) i) u) :
    ∃ β Δ, RankData F o L i u β Δ := by
  have h (y) : ∃ b B, L b B ∧ ∃ t m v, u y = present b B t ∧ F (u y) = degree v ∧
      Pooled o b B m ∧ RankCondition b B m t v i := by
    obtain ⟨v,e,b,B,t,m,j,l,p,w⟩ := d.member y
    exact ⟨b,B,l,t,m,v,j,e,p,w⟩
  let β := fun y => choose (h y)
  let Δ := fun y => choose (choose_spec (h y))
  have b := fun y => choose_spec (choose_spec (h y))
  have g : ∀ y, Coordinates (Δ y) := fun y => q _ _ (b y).1
  have v (π : Real M → Real M → Real M)
      (p : ∀ {Γ : Type u} {A : Ctx M Γ} {B D : Γ → Real M},
        RV A B → RV A D → RV A (fun z => π (B z) (D z))) :
      Field (fun y => (π (β y) (Δ y)).v) := by
    apply field_of_def
    intro Γ A X w
    have h₀ : RV A (fun z => u (X z)) := d.field.graph w
    apply V.spec (r:=fun z v => ∃ b B t, u (X z) = present b B t ∧ L b B ∧ v = (π b B).v)
    · apply D.exR; apply D.exR; apply D.exR
      let r := (RV.view (V.last A.up)).up.up
      let s := (RV.view (V.last A.up.up)).up
      let t := RV.view (V.last A.up.up.up)
      exact (Representation.eqD h₀.up.up.up.up (presentVarD r s t)).and
        ((a r s).and ((V.last A).up.up.up.eq (p r s).v))
    intro z x
    obtain ⟨t,_,_,f,_⟩ := (b (X z)).2
    constructor
    · rintro ⟨r,s,l,e,j,rfl⟩
      obtain ⟨rfl,rfl,_⟩ := decode_unique (g _) (q _ _ j) (f.symm.trans e)
      rfl
    exact fun z₀ => ⟨_,_,t,f,(b (X z)).1,z₀⟩
  refine ⟨β,Δ,d,v (fun b _ => b) (fun r _ => r),v (fun _ B => B) (fun _ s => s),
    ⟨g,?_⟩,fun y => (b y).1,fun y => (b y).2⟩
  intro r n
  obtain ⟨t,_,_,p,_⟩ := (b r).2
  obtain ⟨l,k⟩ := decode_continuous (g r) (β r) t n
  refine ⟨l,fun s w => ?_⟩
  obtain ⟨z,_,_,j,_⟩ := (b s).2
  apply k _ _ z (g s)
  rw [←p,←j]
  exact d.continuous w

end MartinLR
