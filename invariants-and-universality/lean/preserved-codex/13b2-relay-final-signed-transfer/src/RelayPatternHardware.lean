import RelayPatternCollect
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

structure hardware (V : ZFCModel.{0}) (J : V.obj) (r : GraphReader V) : Prop where
  grid : Grid V r.grid
  index : Grid V r.index
  dense : V.mem r.dense (C V)
  reply : V.mem r.reply (C V)
  domain : V.mem r.domain (C V)
  edges : V.mem r.edges (C V)
  bits : V.mem r.bits (C V)
  start : V.mem r.start V.omega
  zero : V.mem r.zero V.omega
  numbered : ∃ B, Numbering V B r.tags
  listing : ∃ A, V.Map r.listing V.omega A ∧ V.Onto r.listing V.omega A ∧ V.sub J A

def stored (V : ZFCModel.{0}) (r : GraphReader V) :=
  [r.grid,r.index,r.dense,r.reply,r.domain,r.edges,r.bits,r.start,r.tags,r.zero]

theorem hardware.box {r : GraphReader V} (d : hardware V J r) (n : V.mem J V.omegaOne) :
    ∃ S, alphabet V J S ∧ ∀ x ∈ stored V r, V.mem x S := by
  obtain ⟨B,m⟩ := d.numbered
  obtain ⟨S,a⟩ := alphabet.make n
  obtain ⟨_,b,_,u⟩ := a.rounded m
  obtain ⟨_,c,k,w⟩ := b.ordered
  obtain ⟨A,e,l,y⟩ := c.ordered
  have ord := c.transitive _ c.omega
  have addr (π) (g : Grid V π) : V.sub π A := by
    intro x i
    obtain ⟨T,t,h,_⟩ := g
    obtain ⟨z,j,rfl⟩ := h.1 _ i
    obtain ⟨p,q,p',q',eq⟩ := (t _).mp j
    refine y _ _ ?_ (ord _ (h.2 _ j).1)
    rw [eq]
    exact w _ _ (b.transitive _ b.omega _ p') (b.transitive _ b.omega _ q')
  have tags : V.sub r.tags A := by
    intro x i
    obtain ⟨z,t,z',t',rfl⟩ := u.2 x i
    exact y _ _ (k _ z') (ord _ t')
  have real (x) (h : V.mem x (C V)) := fun z i => l _ (ord _ ((V.laws.power_spec _ _).mp h z i))
  suffices v : ∀ x ∈ stored V r, V.sub x A by
    obtain ⟨_,a',_,j⟩ := e.store _ v
    exact ⟨_,a',j⟩
  intro x j
  simp only [stored,List.mem_cons,List.not_mem_nil,or_false] at j
  rcases j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact addr _ d.grid
  · exact addr _ d.index
  · exact real _ d.dense
  · exact real _ d.reply
  · exact real _ d.domain
  · exact real _ d.edges
  · exact real _ d.bits
  · exact e.transitive _ (e.transitive _ e.omega _ d.start)
  · exact tags
  exact e.transitive _ (e.transitive _ e.omega _ d.zero)

end IU13B2.Dyadic.InternalTree.Loom
