import RelayRadarMaps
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

theorem Switch.refine_forward [Countable V.obj] (d : Switch O O' liftTo goBack)
    (M : Presentation O) (k : DenseOn V M.carrier M.edges D) (i : O'.valid q) :
    ∃ t p, Refines O' t q ∧ V.mem p D ∧ enters O O' liftTo t p := by
  obtain ⟨x,h,z,_⟩ := d.covers _ i
  obtain ⟨p,m,w⟩ := k.2 x ((M.valid _).mpr h)
  have e := (M.edge _ _).mp w
  obtain ⟨r,v,u,_⟩ := d.exact _ e.1
  obtain ⟨B,b,j⟩ := generate O' v
  have m₀ := z b ((d.forward b _ ((u b).mpr j)).2 _ e)
  obtain ⟨t,_,tr,tq⟩ := b.directed _ j _ m₀
  exact ⟨t,p,tq,m,tr.1,e.1,fun {_} g l => (u g).mpr (g.weaker _ l _ tr)⟩

theorem Switch.refine_back [Countable V.obj] (d : Switch O O' liftTo goBack)
    (M' : Presentation O') (k : DenseOn V M'.carrier M'.edges D) (i : O.valid p) :
    ∃ t q, Refines O t p ∧ V.mem q D ∧ obliges O O' liftTo t q := by
  obtain ⟨x,h,_,z⟩ := d.exact _ i
  obtain ⟨q,m,w⟩ := k.2 x ((M'.valid _).mpr h)
  have e := (M'.edge _ _).mp w
  obtain ⟨r,v,y,u⟩ := d.covers _ e.1
  obtain ⟨G,g,j⟩ := generate O v
  have m₀ := (z g).mpr (d.backward g _ (u g j) _ e)
  obtain ⟨t,_,tr,tp⟩ := g.directed _ j _ m₀
  exact ⟨t,q,tp,m,tr.1,e.1,fun {_} b l => y b ((d.forward b _ l).2 _ tr)⟩

theorem switch_meets {R : V.obj → V.obj → Prop} (M : Presentation O) (g : Generic O G)
    (m : V.Rel M.carrier X T R) (s : V.sub D X)
    (k : ∀ p, O.valid p → ∃ t q, Refines O t p ∧ V.mem q D ∧ R t q) :
    ∃ p ∈ G, ∃ q, V.mem q D ∧ R p q := by
  obtain ⟨U,u⟩ := V.cut M.carrier (push D (V.env T))
    (fun z => ∃ q, V.mem q (z 1) ∧ V.atPair (z 2) (z 0) q) (by int16410)
  have v (p) : V.mem p U ↔ V.mem p M.carrier ∧ ∃ q, V.mem q D ∧ R p q :=
    (u p).trans (and_congr_right fun j => exists_congr fun q =>
      and_congr_right fun i => m.2 p q j (s q i))
  have d : DenseOn V M.carrier M.edges U := by
    refine ⟨fun _ h => ((v _).mp h).1,?_⟩
    intro p h
    obtain ⟨t,q,e,f,c⟩ := k p ((M.valid _).mp h)
    exact ⟨t,(v _).mpr ⟨(M.valid _).mpr e.1,q,f,c⟩,(M.edge _ _).mpr e⟩
  obtain ⟨p,r,j⟩ := (to_meets M g).meets U d
  exact ⟨p,j,((v _).mp r).2⟩

end IU13B2.Dyadic.InternalTree.Loom
