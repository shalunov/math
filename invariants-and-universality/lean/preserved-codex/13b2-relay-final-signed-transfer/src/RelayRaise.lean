import RelayExactPrefix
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

def raisedFilter (V : ZFCModel.{0}) (A R L a : V.obj) (G : Set V.obj)
    (E : ZFCModel.{0}) (val : V.obj → E.obj) (F : Set E.obj) :=
  envelope V A R L {p | activePoint V A R a G E val F p}

theorem PrefixView.raise_filter [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (o : Mounted s₁ N₀ Y₀ U₀ S₀) (j : Classical.choose ciDenseHere ∈ l)
    (b : Classical.choose ciCompatible ∈ l)
    (m : ∀ φ ∈ sheetRequests, φ ∈ forms) (n : ∀ φ ∈ asks ciForkSet, φ ∈ forms)
    (i : V.mem P A) (y : V.mem R A)
    {X₁ p q t r : E.obj} {W : Stock E}
    (h : Basis E (readDomain e D G₀)) (z : FirstTrace.Roster E (readDomain e D G₀) X₁ p)
    (w : Portion E (readDomain e D G₀) W.Q q) (u : TripleDomain E (readDomain e D G₀) p q t r)
    {F : Set E.obj} (g : LocalFilter E t r (readDomain e D G₀) F) :
    let J := raisedFilter V A R L a G E (localValue e G₀ f) F
    LocalFilter V R L A J ∧ segment V J Q = Reading.Trace V A G ∧
    LocalFilter V (V.app f R) (V.app f L) U (ownFilter V A f J) ∧
    segment V (ownFilter V A f J) (V.app f Q) = ownFilter V A f G := by
  let I := {p | activePoint V A R a G E (localValue e G₀ f) F p}
  let J := envelope V A R L I
  have d : Hits V R L A I := by
    intro X x k
    obtain ⟨_,_,_,p₀,i₀,c₀,x₀,a₀,g₀,m₀,f₀⟩ := v.successor_hits o j m i y h z w u g x k
    exact ⟨_,⟨p₀,k.1 _ x₀,_,_,c₀,i₀,g₀,a₀,m₀,f₀⟩,p₀,x₀⟩
  have c := v.w.c
  have r : LocalFilter V R L A J := envelope_local c v.large n y v.w.oldOrder
    (cut_order s₁.it.orderOn s₁.right) (fun _ f => ⟨f.1,f.2.1⟩) d
    (fun _ m _ n => v.active_compatible o b h z w u g m n)
  have ep := v.exact_prefix n y d (by
    rintro _ ⟨_,k,_,_,p₁,_,m₁,_,h₁,_⟩
    exact ⟨k,_,p₁,h₁,m₁⟩)
  refine ⟨r,ep,(own_local c v.large.transitive v.w.dense y v.w.oldOrder).mpr ?_,?_⟩
  · have eq : Reading.Trace V A J = J := Set.ext fun _ =>
      ⟨fun m => m.2,fun m => ⟨(r.inside _ m).1,m⟩⟩
    change LocalFilter V R L A (Reading.Trace V A J)
    rwa [eq]
  · change segment V (ownFilter V A f J) (V.app f Q) = _
    rw [← projected_own c (v.w.cuts _ _ v.pos s₁.left).1,show segment V J Q = _ from ep]
    ext x
    exact ⟨fun ⟨_,t,k,u⟩ => ⟨_,t,k.2,u⟩,fun ⟨_,t,k,u⟩ => ⟨_,t,⟨t,k⟩,u⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
