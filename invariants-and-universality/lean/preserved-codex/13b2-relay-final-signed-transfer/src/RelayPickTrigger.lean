import RelayPickCollapse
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


variable {d : Cross.Stage V P L T D₀ X Y i}
theorem separate_trigger (c : Collapse V U U U f [])
    (o : Mounted d N₀ Y₀ U₀ S₀)
    (g : Generic (internalOrder d.it.orderOn) G)
    (v : Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) (ownFilter V U f I))
    (p₀ : V.mem p U) (p₁ : V.mem p A) (W : Stock (d.world g)) :
    let e := checkInclusion d.site (d.before g)
    let j := (d.before g).name
    p ∈ raisedFilter V U A R i I (d.world g) (localValue e (j τ) f) (d.active g W) ↔
      ∃ w ∈ segment V G Y, ∃ r, V.atPair w i r ∧
        trigger (d.world g) (e.j U) (e.j U) (e.j A) (e.j R) (e.j i) (e.j f)
          (j τ) (j N₀) (j Y₀) (e.j p) (j r) := by
  intro e j
  obtain ⟨M,x,y,_,_,l,_⟩ := o.evaluated g W
  change j N₀ = M.carrier at x
  change j Y₀ = M.edges at y
  rw [x,y,trigger_iff c v p₀ p₁ M l]
  constructor
  · rintro ⟨_,⟨_,k,_,h,r⟩,_,_,_,m,n,_,_,u,z,t⟩
    exact ⟨_,k,_,h,_,_,_,m,n,_,_,u,z,(M.edge _ _).mpr (r.trans ((M.edge _ _).mp t))⟩
  rintro ⟨_,k,_,h,t⟩
  have u := t.choose_spec.choose_spec.choose_spec.2.2.choose_spec.choose_spec.2.2
  exact ⟨_,⟨_,k,_,h,self ((M.edge _ _).mp u).1⟩,t⟩

def newRows (d : Cross.Stage V P L T D₀ X Y i) (U B R f A τ K : V.obj) :=
  boundedRows V B Y K ∧
    ∀ {G}, ∀ g : Generic (internalOrder d.it.orderOn) G, ∀ I,
      Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) (ownFilter V U f I) →
      ∀ W : Stock (d.world g),
        let e := checkInclusion d.site (d.before g)
        let j := (d.before g).name
        projectedHit V K G = raisedFilter V U A R i I (d.world g)
          (localValue e (j τ) f) (d.active g W)

end IU13B2.Dyadic.InternalTree.Loom
