import RelayMeets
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

theorem TripleDomain.pair_below (u : TripleDomain V U P Q T L)
    (o : Basis V U) (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (g : FirstMaster V U X P p F f (V.sUnion F)) (e : Edges V X Q (V.sUnion F) R)
    (m : V.mem (V.ordered a x) T) (n : V.mem (V.ordered b y) T)
    (h : V.mem a F) (s : V.sub b a) (i : V.atPair R x y) :
    V.atPair L (V.ordered a x) (V.ordered b y) := by
  have c := (u.small m).2.1
  have d := (u.small n).2.1
  obtain ⟨_,_,_,rfl⟩ := split_stock W ((w _).mp c).2
  obtain ⟨_,_,_,rfl⟩ := split_stock W ((w _).mp d).2
  refine (u.edges.2 _ _ m n).mpr ((step_simple _ _ _ _ _).mpr ⟨s,
    (edge_pair _ _ _ _ _ _ _ _).mpr (revert_compare g.master.valid
      (g.extendsFilter _ h).2.2 ?_ (broaden o r w e c d i))⟩)
  intro z j
  obtain ⟨_,l⟩ := (u.small n).2.2 _ _ rfl _ j
  exact ⟨_,s _ l⟩

theorem TripleDomain.directed (u : TripleDomain V U P Q T L)
    (o : Basis V U) (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (g : FirstMaster V U X P p F f (V.sUnion F)) (e : Edges V X Q (V.sUnion F) R)
    (h : Generic (tripleOrder W) G) (k : V.sUnion F ∈ firstFilter V G)
    (m : x ∈ filtered V T G) (n : y ∈ filtered V T G) :
    ∃ z ∈ filtered V T G, V.atPair L z x ∧ V.atPair L z y := by
  obtain ⟨a,i,X₁,j,rfl,_⟩ := (u.points _).mp m.2
  obtain ⟨b,l,Y₁,s,rfl,_⟩ := (u.points _).mp n.2
  have f₀ := factor_first h
  obtain ⟨t,x⟩ := (pair_mem h (u.big r w m.2)).mp m.1
  obtain ⟨u₀,y⟩ := (pair_mem h (u.big r w n.2)).mp n.1
  obtain ⟨d,md,da,db⟩ := g.filter.directed _ _
    ((g.trace f₀ k _ i).mp t) ((g.trace f₀ k _ l).mp u₀)
  obtain ⟨z,⟨q,r₀⟩,v₁,v₂⟩ := second_directed o r w g e f₀ k (factor_second h)
    (x := X₁) (y := Y₁) ⟨j,x⟩ ⟨s,y⟩
  obtain ⟨_,_,_,rfl⟩ := split_stock W ((w _).mp q).2
  obtain ⟨p₀,t₀⟩ := hands_inside r w q
  obtain ⟨_,b₀,c₀⟩ := in_filter_hand r g.filter p₀ t₀
  obtain ⟨_,m₀,i₀,j₀⟩ := g.filter.directed _ _ md b₀
  have z₀ := u.build (g.filter.sub _ m₀) q (fun _ a => by
    obtain ⟨_,y⟩ := c₀ _ a
    exact ⟨_,j₀ _ y⟩)
  exact ⟨_,⟨(pair_mem h (u.big r w z₀)).mpr ⟨f₀.weaker _ k _ (g.extendsFilter _ m₀),r₀⟩,z₀⟩,
    u.pair_below o r w g e z₀ m.2 m₀ (down da i₀) v₁,
    u.pair_below o r w g e z₀ n.2 m₀ (down db i₀) v₂⟩

end IU13B2.Dyadic.InternalTree.Loom
