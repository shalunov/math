import RelayBoundIssued
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def enabledCell (V : ZFCModel.{0}) (P L X B g i n : V.obj) :=
  ∃ a, V.mem a X ∧ V.atPair g i a ∧ ∃ p, V.mem p P ∧ ∃ q, V.mem q P ∧
    Wire V B a n p q ∧ ∃ t, V.mem t P ∧ V.atPair L t p ∧ V.atPair L t q

theorem ciEnabled : codesIn (fun V _ r =>
    enabledCell V (r 5) (r 6) (r 10) (r 28) (r 27) (r 0) (r 1)) :=
  ciBex 10 (ciAnd (ciEntry 28 1 0) (ciBex 6 (ciBex 7
    (ciAnd (ciFeed 31 2 4 1 0) (ciBex 8 (ciAnd (ciEntry 10 0 2) (ciEntry 10 0 1)))))))

noncomputable def signalQueries := ciEnabled.choose :: .mem 0 10 :: machineQueries

theorem enabledCell.up (h : enabledCell V P L X B g i n) (e : Inclusion V E) :
    enabledCell E (e.j P) (e.j L) (e.j X) (e.j B) (e.j g) (e.j i) (e.j n) := by
  obtain ⟨a,u,v,p,x,q,y,d,t,m,k,l⟩ := h
  exact ⟨_,(e.mem _ _).mpr u,(e.graph _ _ _).mpr v,_,(e.mem _ _).mpr x,_,(e.mem _ _).mpr y,
    (wire_up e _ _ _ _ _).mpr d,_,(e.mem _ _).mpr m,(e.graph _ _ _).mpr k,(e.graph _ _ _).mpr l⟩

theorem enabledCell.down (e : Inclusion V E)
    (h : enabledCell E (e.j P) (e.j L) (e.j X) (e.j B) (e.j g) (e.j i) (e.j n)) :
    enabledCell V P L X B g i n := by
  obtain ⟨a,u,v,p,x,q,y,d,t,m,k,l⟩ := h
  obtain ⟨_,u',rfl⟩ := (e.members _ _).mp u
  obtain ⟨_,x',rfl⟩ := (e.members _ _).mp x
  obtain ⟨_,y',rfl⟩ := (e.members _ _).mp y
  obtain ⟨_,m',rfl⟩ := (e.members _ _).mp m
  exact ⟨_,u',(e.graph _ _ _).mp v,_,x',_,y',(wire_up e _ _ _ _ _).mp d,
    _,m',(e.graph _ _ _).mp k,(e.graph _ _ _).mp l⟩

theorem wire_filter : ByWitness V B F a n ↔ ∃ p, V.mem p F ∧ ∃ q, V.mem q F ∧ Wire V B a n p q :=
  ⟨fun ⟨p,q,x,y,i,j,r⟩ => ⟨p,i,q,j,x,y,r⟩,fun ⟨p,i,q,j,x,y,r⟩ => ⟨p,q,x,y,i,j,r⟩⟩

theorem signal_from_filter (h : LocalFilter V P L U (SetOf V F))
    (u : V.mem a X) (v : V.atPair g i a) (w : ByWitness V B F a n) :
    enabledCell V P L X B g i n := by
  obtain ⟨p,b,q,c,d⟩ := wire_filter.mp w
  obtain ⟨t,k,l,r⟩ := h.directed _ b _ c
  exact ⟨a,u,v,p,(h.inside _ b).2,q,(h.inside _ c).2,d,t,(h.inside _ k).2,l,r⟩

end IU13B2.Dyadic.InternalTree.Loom
