import RelayThreadExcess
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

theorem Reindex.recover (w : Reindex V P L k χ H A U f D forms)
    (sys : System V P L T D₀ φ ψ) (g : Generic (internalOrder sys.iter.orderOn) G)
    (j : LocalFilter V P L A I)
    (t : InternalTrace e A I) (t' : InternalTrace e A G)
    (next : ∀ a, V.mem a A → V.mem a V.omegaTwo →
      (∀ p, V.mem p P → V.mem p A → early V p a → p ∈ I → p ∈ G) →
      ∀ q, V.mem q P → V.mem q A → early V q (V.succ a) → q ∈ I → q ∈ G) :
    I = Reading.Trace V A G := by
  have sub : ∀ x, x ∈ I → x ∈ G := by
    intro x h
    by_contra n
    obtain ⟨u,v⟩ := j.inside _ h
    obtain ⟨b,y,r,i,l,m,o,k⟩ := first_excess sys.iter t t' v u ⟨h,n⟩
    apply o
    apply (support_test sys g r).mpr
    intro a z q pr
    obtain ⟨_,_,s,d⟩ := sys.iter.supports _ r
    have a₀ := s _ ((d _).mp z)
    have a₁ := w.basic.2.2.1 _ _ r i z
    have q₁ := w.basic.2.2.2.2.2.1 _ _ _ i (w.basic.2.2.2.1 _ a₀ a₁) pr
    obtain ⟨q₀,q₂,_⟩ := sys.iter.projections.restrict _ (next_coord a₀) _ _ r pr
    exact next _ a₁ a₀ (k _ (l _ z)) _ q₀ q₁ (prefix_early pr) (j.weak _ m _ q₁ q₀ q₂)
  ext p
  refine ⟨fun m => ⟨(j.inside _ m).1,sub _ m⟩,?_⟩
  rintro ⟨m,n⟩
  obtain ⟨_,i,r⟩ := old_fork w.pick.1.c w.high
    (fun _ k => w.old _ (List.mem_append_right _ (List.mem_append_left _ k)))
    w.basic.2.1 w.pick.1.oldOrder m m
  obtain ⟨_,v,_,z⟩ := j.meets _ i (fork_is_dense sys.iter.orderOn (g.valid _ n) r)
  have l := ((r _).mp z).2.1
  apply j.weak _ v _ m (g.valid _ n)
  apply l.resolve_right
  intro b
  obtain ⟨_,u,w₁,w₂⟩ := g.directed _ (sub _ v) _ n
  exact b ⟨_,g.valid _ u,w₁.2.2,w₂.2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
