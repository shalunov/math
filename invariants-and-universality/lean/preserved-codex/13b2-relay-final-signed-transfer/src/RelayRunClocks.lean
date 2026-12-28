import RelayRunCoherent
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

theorem RouteIn.clocks (r : RouteIn V P L A J f π g)
    (w : Reindex V P L k χ H A U f D forms) (sub : V.sub J V.omegaTwo) :
    ∃ u v, V.Map u V.omega V.omegaTwo ∧ V.Map v V.omega P ∧
      ∀ n i b N F, V.mem n V.omega → cell V g n i b N F → V.app u n = V.app f i ∧ V.app v n = b := by
  obtain ⟨_,h⟩ := V.relate V.omega V.omegaTwo (push g (V.env f))
    (fun s => ∃ i b N F, cell V (s 2) (s 0) i b N F ∧ V.atPair (s 3) i (s 1))
    (by unfold cell tuple5 Rise.Record; int16410)
  obtain ⟨_,m⟩ := V.relate V.omega P (V.env g)
    (fun s => ∃ i N F, cell V (s 2) (s 0) i (s 1) N F) (by unfold cell tuple5 Rise.Record; int16410)
  obtain ⟨u,t,k⟩ := select h (by
    intro n n₀
    obtain ⟨_,_,_,_,v⟩ := r.total _ n₀
    have s := r.sound _ _ _ _ _ n₀ v
    exact ⟨_,(w.shorter s.2.1 (sub _ s.1)).2.2.1,_,_,_,_,v,(w.pick.1.c.maps.1.2 _ s.2.1).2⟩)
  obtain ⟨v,z,j⟩ := select m (by
    intro n n₀
    obtain ⟨_,_,_,_,v⟩ := r.total _ n₀
    exact ⟨_,(r.sound _ _ _ _ _ n₀ v).condition,_,_,_,v⟩)
  refine ⟨_,_,t,z,?_⟩
  intro n i b N F n₀ x
  obtain ⟨_,_,_,_,e,a⟩ := k _ n₀
  obtain ⟨_,_,_,y⟩ := j _ n₀
  obtain ⟨rfl,_,_,_⟩ := r.unique x e
  exact ⟨(map_at w.pick.1.c.maps.1 a).symm,(r.unique y x).2.1⟩

theorem station.earlyAt (s : station V P L A J f i b N F)
    (m : V.Map f A U) : early V b (V.app f i) := by
  obtain ⟨_,_,_,c,h⟩ := s.get m
  exact ((c _).mp h.1).2

theorem RouteIn.line [Countable V.obj] (r : RouteIn V P L A J f π g)
    (w : Reindex V P L k χ H A U f D forms) (it : Iteration V P L T D₀)
    (sub : V.sub J V.omegaTwo)
    (n₀ : V.mem n V.omega) (m₀ : V.mem m V.omega) (le : V.sub n m)
    (p : cell V g n i b N F) (t : cell V g m j q K B) :
    V.sub (V.app f i) (V.app f j) ∧ V.atPair L q b ∧ Bank13B2.Prefix V q (V.app f i) b := by
  have d := r.cohere w it sub n₀ m₀ le p t
  have h := r.sound _ _ _ _ _ n₀ p
  have k := r.sound _ _ _ _ _ m₀ t
  obtain ⟨_,c⟩ := cut_exists V P i
  have a := (d.read w.pick.1.c.maps.1 c).1
  exact ⟨CollapseSub w.pick.1.c h.2.1 k.2.1 d.1,
    (it.projections.restrict _ (w.shorter h.2.1 (sub _ h.1)).2.2.1 _ _ k.condition a).2.1,a⟩

end IU13B2.Dyadic.InternalTree.Loom
