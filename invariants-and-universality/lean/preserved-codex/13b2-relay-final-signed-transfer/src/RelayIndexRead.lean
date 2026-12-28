import RelayIndexPanel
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

theorem mountedDigits.decode {a : Plate V} {r : GraphReader V}
    (h : signedPanel V pulseQueries π S P L (refArgs V r π z) a)
    (w : alphabet V J S) (pt : pointsTo V π S J a n)
    (b : mountedDigits V φ l pulseQueries a n π z x y β)
    (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V)) (u : V.mem y (C V)) :
    mountedPanel V φ l pulseQueries S J P L (refArgs V r π z) π z x y β := by
  obtain ⟨r',D,Q,R,B,c,H,i,q,s,p,j,o,f,dec,match',u₀,j₀,l₁,deck⟩ := b
  obtain ⟨U,Y,d,z',k,e⟩ := p.diagram.read
  have sub := (V.laws.power_spec _ _).mp p.diagram.column.1
  have ω := (z'.omega_iff p.chart (sub _ p.omega)).mp p.natural
  obtain ⟨x₀,y₀⟩ := (pairedWindow p.diagram z' k e g p.chart p.omega ω p.enters m v u).mp ⟨p,j⟩
  have l₀ := dec.read z' g k x₀.omega p.diagram.carrier p.diagram.order o p.omega p.enters
  rw [ω] at l₀
  obtain ⟨e₁,e₂⟩ := h.read w.transitive z' k (sub _ p.diagram.carrier) (sub _ p.diagram.order)
    (fun i => sub _ (p.enters i)) match'
  have count := size_of_range z'.list z'.onto
  refine ⟨U,Y,_,_,_,_,_,count,x₀,y₀,(z'.bit _ _ (sub _ o) p.diagram.filter).mp f,
    l₀,e₁,e₂,u₀.ready z' k e.ground (ZFCModel.trans (sub_bound k.1) count) g p.omega ω,?_⟩
  obtain ⟨nj,eq⟩ := pt.read w.transitive z' l₁
  have out := (z'.deck_iff k e.ground p.diagram.column g p.omega ω (p.enters 0)
    (e₂.blank w) nj p.diagram.carrier p.diagram.order (p.enters 4) (p.enters 21) (p.enters 22)).mp deck
  change V.app d (s 4) = π at y₀
  rwa [eq,y₀] at out

end IU13B2.Dyadic.InternalTree.Loom
