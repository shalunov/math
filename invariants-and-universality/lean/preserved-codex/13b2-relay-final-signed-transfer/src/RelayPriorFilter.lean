import RelayPriorCover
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

theorem prior_filter
    (sys : System V P L T D₀ φ ψ) (o : V.Ordinal J) (t : V.sub J V.omegaTwo)
    (lim : NoLast V J) (r : Cut V P J R)
    (w : Reindex V P L k χ H A U f D forms) (j : V.mem J A) (z : V.mem R A)
    (l : ∀ φ ∈ priorRequests, φ ∈ forms)
    (v : priorCover V P L A J Y Z G) (g : Hits V R L A (priorRows V A R Y Z G)) :
    LocalFilter V R L A (priorRows V A R Y Z G) := by
  have it := sys.iter
  have u := cut_order it.orderOn r
  refine ⟨fun _ i => ⟨i.1,i.2.1⟩,?_,?_,?_,g⟩
  · obtain ⟨_,i,_⟩ := g _ z ⟨fun _ i => i,fun _ i => ⟨_,i,u.refl _ i⟩⟩
    exact ⟨_,i⟩
  · intro p i q m n h
    refine ⟨m,n,?_⟩
    intro a N b x e
    obtain ⟨i₀,j₀,Q,c,a'⟩ := v.1 _ _ b
    obtain ⟨y,k⟩ := prefix_exists V p a
    have q₀ := ((r _).mp n).1
    have x₀ := (it.projections.restrict _ (t _ j₀) _ _ q₀ e).1
    exact a'.weak _ (i.2.2 _ _ b _ k) _ (w.basic.2.2.2.2.2.1 _ _ _ m i₀ e)
      ((c _).mpr ⟨x₀,prefix_early e⟩)
      (restrict_edge it (ord_mem o j₀) q₀ ((r _).mp i.2.1).1 h k e)
  intro p i q m
  obtain ⟨_,x,d,b⟩ := two_support_tests sys o t lim r w j z l i.1 i.2.1 m.1 m.2.1
  obtain ⟨_,n,_,k⟩ := g _ x d
  obtain ⟨_,a,y⟩ := (b _).mp k
  exact ⟨_,n,prior_fork o it t r v w.basic i n a,prior_fork o it t r v w.basic m n y⟩

theorem prior_projects (it : Iteration V P L T D₀) (o : V.Ordinal J)
    (r : Cut V P J R) (r₀ : V.mem R A) (subJ : V.sub J V.omegaTwo) (v : priorCover V P L A J Y Z G)
    (c : Cut V P a Q) (m : V.atPair Z a N)
    (g : LocalFilter V R L A (priorRows V A R Y Z G))
    (w : Reindex V P L k χ H A U f D forms) :
    segment V (priorRows V A R Y Z G) Q = readsRows V Y N G := by
  obtain ⟨a₀,j,Q',c',k⟩ := v.1 _ _ m
  obtain rfl := cut_unique c c'
  have sub := cut_inside c r (o.1 _ j)
  have yes {p} (n : p ∈ priorRows V A R Y Z G) (h : V.mem p Q) :=
    n.2.2 _ _ m _ (earlier_prefix it ((c _).mp h).1 ((c _).mp h).2)
  ext p
  refine ⟨fun y => yes y.1 y.2,?_⟩
  intro l
  obtain ⟨aa,b⟩ := k.inside _ l
  have n : ∀ φ ∈ asks ciForkSet, φ ∈ forms :=
    fun _ u => w.old _ (List.mem_append_right _ (List.mem_append_left _ u))
  obtain ⟨_,u,h⟩ := old_fork w.pick.1.c w.high n (R := R) r₀ w.pick.1.oldOrder aa aa
  obtain ⟨x,e,_,f⟩ := g.meets _ u (fork_is_dense (cut_order it.orderOn r) (sub _ b) h)
  refine ⟨g.weak _ e _ aa (sub _ b) (((h _).mp f).2.1.resolve_right ?_),b⟩
  intro no
  obtain ⟨_,pr⟩ := prefix_exists V x a
  obtain ⟨_,t,y,z⟩ := k.directed _ (e.2.2 _ _ m _ pr) _ l
  have h₀ := (c _).mp (k.inside _ t).2
  obtain ⟨_,v,n',q⟩ := (it.projections.restrict _ (subJ _ j) _ _ ((r _).mp e.2.1).1 pr).2.2.2
    _ h₀.1 h₀.2 y
  exact no (restrict_common it o r e.2.1 (sub _ b)
    ⟨_,v,n',it.transitive _ _ _ v h₀.1 ((c _).mp b).1 q z⟩)

end IU13B2.Dyadic.InternalTree.Loom
