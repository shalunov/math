import RelaySmallPairs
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

structure SetAlgebra (V : ZFCModel.{0}) (H : V.obj) : Prop where
  trans : V.isTrans H
  pair : ∀ {a b}, V.mem a H → V.mem b H → V.mem (V.pair a b) H
  join : ∀ {a}, V.mem a H → V.mem (V.sUnion a) H
  product : ∀ {a b}, V.mem a H → V.mem b H → ∃ t, V.mem t H ∧ V.Product a b t

theorem ambient_algebra (M : Presentation O) (g : Generic O G)
    (h : Universe V k χ H) (p : V.mem M.carrier H) (c : V.Product H M.carrier Z) :
    SetAlgebra (extension M g) (g.name Z) := by
  let E := extension M g
  have dom := (ambient_semantics M g c).domain
  have sub := ambient_subsets M g h p c
  obtain ⟨q,r⟩ := g.nonempty
  have l := h.transitive _ p q ((M.valid _).mpr (g.valid q r))
  have child {a : V.obj} {x : g.Domain} (m : E.mem x (g.name a)) :
      ∃ i, V.mem i (V.sUnion (V.sUnion a)) ∧ g.name i = x := by
    obtain ⟨i,_,_,z,rfl⟩ := (g.members x a).mp m
    exact ⟨_,BinaryNames.childBound_has z,rfl⟩
  have bound {a} (m : V.mem a H) := InternalTree.small_union h (InternalTree.small_union h m)
  refine ⟨ambient_transitive M g h.transitive c,?_,?_,?_⟩
  · intro x y a b
    obtain ⟨i,u,rfl⟩ := (dom _).mp a
    obtain ⟨j,v,rfl⟩ := (dom _).mp b
    exact (dom _).mpr ⟨_,pair_in h l u v,raw_pair M g r _ _⟩
  · intro x a
    obtain ⟨i,u,rfl⟩ := (dom _).mp a
    obtain ⟨Y,z,y⟩ := ambient_set M g h p c (InternalTree.small_union h (bound (bound u)))
    apply sub _ z
    intro t m
    obtain ⟨w,j,k⟩ := (E.laws.union_spec _ _).mp m
    obtain ⟨b,v,rfl⟩ := child j
    obtain ⟨a',o,rfl⟩ := child k
    obtain ⟨b',m,n⟩ := (V.laws.union_spec _ _).mp o
    obtain ⟨b'',f,e⟩ := (V.laws.union_spec _ _).mp m
    exact (y _).mpr ⟨_,(V.laws.union_spec _ _).mpr
      ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,v,f⟩,e⟩,n⟩,rfl⟩
  intro x y a b
  obtain ⟨i,u,rfl⟩ := (dom _).mp a
  obtain ⟨j,v,rfl⟩ := (dom _).mp b
  obtain ⟨S,s,w⟩ := small_pair_set h l (bound u) (bound v)
  obtain ⟨Y,z,t⟩ := ambient_set M g h p c s
  obtain ⟨B,f⟩ := E.cartesian (g.name i) (g.name j)
  refine ⟨B,sub _ z B ?_,f⟩
  intro o m
  obtain ⟨a',b',e,k,rfl⟩ := (f _).mp m
  obtain ⟨a₀,q₀,rfl⟩ := child e
  obtain ⟨b₀,r₀,rfl⟩ := child k
  exact (t _).mpr ⟨_,w _ _ q₀ r₀,raw_ordered M g r _ _⟩

end IU13B2.Dyadic.InternalTree.Loom
