import ShuttleSpace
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem own_prefix (c : Collapse V H A U f forms)
    (p₀ : V.mem p A) (a₀ : V.mem a A) (q₀ : V.mem q A) (b : Bank13B2.Prefix V p a q) :
    Bank13B2.Prefix V (V.app f p) (V.app f a) (V.app f q) := by
  intro x
  constructor
  · intro d
    obtain ⟨z,i,j,rfl⟩ := (c.graph.image q₀).mp d
    obtain ⟨k,m,n,rfl,t⟩ := (b _).mp j
    have w := (c.unpack i).1
    exact ⟨(c.reflects i p₀).mpr k,_,_,c.ordered i,(c.reflects w a₀).mpr t⟩
  rintro ⟨d,u,v,rfl,h⟩
  obtain ⟨y,z,i,j,t,rfl,rfl⟩ := unpack_packet c p₀ d
  exact (c.graph_entry q₀ i j).mpr ((restrict_pair b _ _).mpr ⟨t,(c.reflects i a₀).mp h⟩)

theorem own_early (c : Collapse V H A U f forms) (it : Iteration V P L T D₀)
    (m : V.mem p P) (p₀ : V.mem p A) (a₀ : V.mem a A) :
    early V (V.app f p) (V.app f a) ↔ early V p a := by
  constructor
  · rintro b x ⟨y,d⟩
    obtain ⟨x₀,y₀⟩ := packet_in c it m p₀ d
    exact (c.reflects x₀ a₀).mp (b _ ⟨_,(c.graph_entry p₀ x₀ y₀).mpr d⟩)
  rintro b x ⟨y,d⟩
  obtain ⟨u,v,i,_,t,rfl,_⟩ := unpack_packet c p₀ d
  exact (c.reflects i a₀).mpr (b _ ⟨v,t⟩)

theorem own_cut (c : Collapse V H A U f forms) (it : Iteration V P L T D₀)
    (m : V.mem P A) (n : V.mem Q A) (a₀ : V.mem a A) (k : Cut V P a Q) :
    Cut V (V.app f P) (V.app f a) (V.app f Q) := by
  intro x
  constructor
  · intro d
    obtain ⟨p,j,t,rfl⟩ := (c.graph.image n).mp d
    obtain ⟨i,v⟩ := (k _).mp t
    exact ⟨(c.reflects j m).mpr i,(own_early c it i j a₀).mpr v⟩
  rintro ⟨d,h⟩
  obtain ⟨p,j,t,rfl⟩ := (c.graph.image m).mp d
  exact (c.reflects j n).mpr ((k _).mpr ⟨t,(own_early c it t j a₀).mp h⟩)

end IU13B2.Dyadic.InternalTree.Loom
