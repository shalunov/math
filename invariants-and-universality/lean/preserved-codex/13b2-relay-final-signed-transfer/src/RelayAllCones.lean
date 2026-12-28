import RelayTargets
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

def projectedHit (V : ZFCModel.{0}) (N : V.obj) (G : Set V.obj) :=
  {p | ∃ y ∈ G, V.atPair N p y}

theorem carrier_test_sound (M : Presentation O) (m : carrierTest V M.edges N D z)
    (g : Generic O G) (i : z ∈ G) :
    ∃ p ∈ projectedHit V N G, V.mem p D := by
  obtain ⟨B,b⟩ := V.cut M.carrier (push D (push N (V.env M.edges)))
    (fun s => ∃ p v, V.mem p (s 1) ∧ V.atPair (s 2) p v ∧ V.atPair (s 3) (s 0) v)
    (by int16410)
  obtain ⟨x,j,h|h⟩ := g.ground B
  · obtain ⟨_,p,v,r,s,t⟩ := (b _).mp h
    exact ⟨_,⟨_,g.weaker _ j _ ((M.edge _ _).mp t),s⟩,r⟩
  obtain ⟨_,_,y,u⟩ := g.directed _ j _ i
  obtain ⟨w,k,t⟩ := m _ ((M.edge _ _).mpr u)
  have r := (M.edge _ _).mp k
  exact (h w (r.trans y) ((b _).mpr ⟨(M.valid _).mpr r.1,t⟩)).elim

theorem carrier_test_complete [Countable V.obj] (M : Presentation O)
    (c : ∀ {G}, Generic O G → z ∈ G → ∃ p ∈ projectedHit V N G, V.mem p D) :
    carrierTest V M.edges N D z := by
  intro u e
  obtain ⟨G,g,m⟩ := generate O ((M.edge _ _).mp e).1
  obtain ⟨_,⟨_,a,b⟩,d⟩ := c g (g.weaker _ m _ ((M.edge _ _).mp e))
  obtain ⟨_,_,t,j⟩ := g.directed _ m _ a
  exact ⟨_,(M.edge _ _).mpr t,_,_,d,b,(M.edge _ _).mpr j⟩

theorem coherence_sound (M : Presentation O) (m : coherenceTest V M.edges N R L z)
    (g : Generic O G) (i : z ∈ G)
    (j : p ∈ projectedHit V N G) (k : q ∈ projectedHit V N G) : Bank13B2.common V R L p q := by
  obtain ⟨_,b,a⟩ := j
  obtain ⟨_,d,c⟩ := k
  obtain ⟨_,u,v,w⟩ := g.directed _ b _ d
  obtain ⟨_,_,x,y⟩ := g.directed _ u _ i
  exact m _ ((M.edge _ _).mpr y) _ _ _ _ a c
    ((M.edge _ _).mpr (x.trans v)) ((M.edge _ _).mpr (x.trans w))

theorem coherence_complete [Countable V.obj] (M : Presentation O)
    (c : ∀ {G}, Generic O G → z ∈ G → ∀ p ∈ projectedHit V N G,
      ∀ q ∈ projectedHit V N G, Bank13B2.common V R L p q) :
    coherenceTest V M.edges N R L z := by
  intro u e p q v w n m b a
  obtain ⟨_,g,i⟩ := generate O ((M.edge _ _).mp e).1
  exact c g (g.weaker _ i _ ((M.edge _ _).mp e)) _
    ⟨_,g.weaker _ i _ ((M.edge _ _).mp b),n⟩ _ ⟨_,g.weaker _ i _ ((M.edge _ _).mp a),m⟩

end IU13B2.Dyadic.InternalTree.Loom
