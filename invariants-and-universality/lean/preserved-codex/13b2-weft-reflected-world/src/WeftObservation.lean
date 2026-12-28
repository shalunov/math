import WeftCutHull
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

theorem cut_signals (sig : PriorSignals V ζ Γ Q L) (r : segment V I Q = G)
    (p₀ : V.mem p Q) (v : V.atPair p a x) (n : V.obj) :
    (∃ y ∈ I, Yes V ζ Γ a x n y) ↔ ∃ y ∈ G, Yes V ζ Γ a x n y := by
  subst G
  exact ⟨fun ⟨y,z,h⟩ => ⟨y,⟨z,(sig _ _ _ _ _ p₀ v h).1⟩,h⟩,
    fun ⟨y,z,h⟩ => ⟨y,z.1,h⟩⟩

theorem cut_observation (it : Iteration V P L T D₀) (sig : PriorSignals V ζ Γ Q L)
    (c : Cut V P J Q) (j : V.mem J V.omegaTwo) (g : Generic (internalOrder it.orderOn) I)
    (r : segment V I Q = G) (a₀ : V.mem a J) (n : V.obj) :
    Observed V ζ π Γ a n I ↔ Observed V ζ π Γ a n G := by
  subst G
  constructor
  · rintro ⟨p,b,x,m,y,v,l,u,z,h⟩
    obtain ⟨q,w⟩ := prefix_exists V p J
    have t := at_prefix it ((meeting_iff _).mp g) j c b w
    have x₀ := (restrict_pair w _ _).mpr ⟨v,a₀⟩
    exact ⟨q,t,x,m,y,x₀,l,u,⟨z,(sig _ _ _ _ _ t.2 x₀ h).1⟩,h⟩
  rintro ⟨p,b,x,m,y,v,l,u,z,h⟩
  exact ⟨p,b.1,x,m,y,v,l,u,z.1,h⟩

theorem unpack_digit (M : Presentation O) (g : Generic O G)
    (w : Watcher V ζ π Γ P B) (incl : ∀ p ∈ G, V.mem p P)
    {s : (extension M g).obj}
    (l : Collects (extension M g) ((checkInclusion M g).j V.omegaTwo)
      ((checkInclusion M g).j B) (filterObj M g) s)
    (a₀ : V.mem a V.omegaTwo) (n₀ : V.mem n V.omega) :
    let E := extension M g
    let e := checkInclusion M g
    E.mem (e.j n) (E.app s (e.j a)) ↔ Observed V ζ π Γ a n G := by
  intro E e
  exact (l.2 _ ((e.mem _ _).mpr a₀) _).trans
    ((and_iff_right ((digit e _).mpr ⟨_,n₀,rfl⟩)).trans (observe_iff M g incl w a₀ n₀))

end IU13B2.Dyadic.InternalTree.Loom
