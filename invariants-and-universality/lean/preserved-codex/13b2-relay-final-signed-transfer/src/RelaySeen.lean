import RelayRequests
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

def appeared (M : Presentation O) (H : V.obj) (G : Set V.obj) (t : V.obj) (φ : Formula) :=
  ∃ p ∈ G, localForce V H M.edges t φ p

theorem query_hit (M : Presentation O) (g : LocalFilter V M.carrier M.edges A G)
    {J : Ter V} (a : querySets V H M.carrier M.edges J A)
    (b : V.mem t A) (l : ∀ {p}, O.valid p → ∃ q, Refines O q p ∧ J H M.edges t q) :
    ∃ p ∈ G, J H M.edges t p := by
  obtain ⟨D,m,r⟩ := a _ b
  have d : DenseOn V M.carrier M.edges D := by
    refine ⟨fun _ j => ((r _).mp j).1,?_⟩
    intro p k
    obtain ⟨q,n,v⟩ := l ((M.valid _).mp k)
    exact ⟨_,(r _).mpr ⟨(M.valid _).mpr n.1,v⟩,(M.edge _ _).mpr n⟩
  obtain ⟨_,z,_,i⟩ := g.meets _ m d
  exact ⟨_,z,((r _).mp i).2⟩

theorem appears_below (M : Presentation O) (g : LocalFilter V M.carrier M.edges A G)
    (a : querySets V H M.carrier M.edges (posOrNeg V φ) A)
    (b : V.mem t A) (m : p ∈ G)
    (d : ∀ q, V.atPair M.edges q p → ∃ r, V.atPair M.edges r q ∧ localForce V H M.edges t φ r) :
    appeared M H G t φ := by
  obtain ⟨q,v,u|u⟩ := query_hit M g a b (local_decide M φ H t)
  · exact ⟨_,v,u⟩
  obtain ⟨r,_,i,j⟩ := g.directed _ m _ v
  obtain ⟨s,l,f⟩ := d r i
  exact (u _ ((M.edge _ _).mpr (((M.edge _ _).mp l).trans ((M.edge _ _).mp j))) f).elim

theorem appears_imp (M : Presentation O) (g : LocalFilter V M.carrier M.edges A G)
    (a : querySets V H M.carrier M.edges (posOrNeg V φ) A)
    (b : querySets V H M.carrier M.edges (posOrNeg V ψ) A)
    (m : V.mem t A) :
    appeared M H G t (.imp φ ψ) ↔ (appeared M H G t φ → appeared M H G t ψ) := by
  constructor
  · rintro ⟨p,u,w⟩ ⟨q,v,j⟩
    obtain ⟨r,c,i,l⟩ := g.directed _ u _ v
    apply appears_below M g b m c
    intro s e
    have z := (M.edge _ _).mp e
    exact w _ ((M.edge _ _).mpr (z.trans ((M.edge _ _).mp i)))
      (lower_force M (z.trans ((M.edge _ _).mp l)) j)
  intro e
  obtain ⟨p,i,w|w⟩ := query_hit M g a m (local_decide M φ H t)
  · obtain ⟨q,v,h⟩ := e ⟨_,i,w⟩
    refine ⟨_,v,fun r j _ => ?_⟩
    have z := (M.edge _ _).mp j
    exact ⟨_,(M.edge _ _).mpr (self z.1),lower_force M z h⟩
  exact ⟨_,i,fun _ j h => (w _ j h).elim⟩

end IU13B2.Dyadic.InternalTree.Loom
