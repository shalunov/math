import RelaySeparation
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

structure PrefixView (s : Cross.Stage V P L T D₀ Q R a) (k χ H A U f D : V.obj)
    (forms l : List Formula) (e : Inclusion V E) (G : Set V.obj) (G₀ : E.obj) : Prop where
  w : ComparisonHull V P L H A U f forms l
  old : keepsChecks V H A
  large : Universe V k χ H
  pos : V.mem a A
  prod : V.Product U U D
  gen : LocalFilter V (V.app f Q) (V.app f L) U (ownFilter V A f G)
  visible : Visible e G₀ (ownFilter V A f G)

noncomputable def readDomain (e : Inclusion V E) (D : V.obj) (G₀ : E.obj) :=
  interpret E G₀ (e.j D)

theorem PrefixView.realized (v : PrefixView s₁ k χ H A U f D forms l e G G₀) :
    let X := readDomain e D G₀
    E.isTrans X ∧ E.sub (e.j U) X ∧ E.mem E.omega X ∧ Count E X ∧
    (∃ b, E.Map b E.omega X ∧ E.Onto b E.omega X) ∧
      readings V A E (localValue e G₀ f) X := by
  obtain ⟨j,R',i,t⟩ := v.w.cuts _ _ v.pos s₁.left
  have y := (own_local v.w.c v.large.transitive v.w.dense j v.w.oldOrder).mp v.gen
  let M := t.showOrder (cut_order s₁.it.orderOn s₁.left)
  have a₀ : NameSlice M H A U f forms (Reading.Trace V A G) :=
    ⟨v.large.transitive,v.w.c,(v.w.requests _ _ j i).1,t.filter y⟩
  have vis' : Visible e G₀ (ownFilter V A f (Reading.Trace V A G)) := by
    have s : ownFilter V A f (Reading.Trace V A G) = ownFilter V A f G := by
      ext x
      exact ⟨fun ⟨_,h,⟨_,r⟩,k⟩ => ⟨_,h,r,k⟩,fun ⟨_,h,r,k⟩ => ⟨_,h,⟨h,r⟩,k⟩⟩
    exact s.symm ▸ v.visible
  obtain ⟨a,b,c,d,r⟩ := a₀.domain_data vis' v.old j v.prod
  exact ⟨a,b,c,d,r,(a₀.model vis' v.prod).domain⟩

theorem PrefixView.carrier (v : PrefixView s₁ k χ H A U f D forms l e G G₀) :
    V.mem s₁.site.carrier H := by
  have w := (v.w.cuts _ _ v.pos s₁.left).1
  unfold Cross.Stage.site
  rw [graph_carrier]
  exact v.w.c.hull.inside _ w

theorem PrefixView.transfer [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (u : φ ∈ l) (r : ∀ i, V.mem (r₀ i) A)
    (hf : ∀ B, V.Product H s₁.site.carrier B → ∀ I,
      ∀ g' : Generic (internalOrder s₁.it.orderOn) I,
      Sat (s₁.world g') ((s₁.before g').name B) ((s₁.before g').name ∘ r₀) φ) :
    Sat E (readDomain e D G₀) (localValue e G₀ f ∘ r₀) φ := by
  obtain ⟨B,b⟩ := V.cartesian H s₁.site.carrier
  obtain ⟨_,⟨p,m,j,rfl⟩⟩ := v.gen.inhabited
  have b' : V.Product H Q B := by
    unfold Cross.Stage.site at b
    rwa [graph_carrier] at b
  exact v.w.downward v.large s₁ v.pos v.prod b' ((own_iff v.w.c m).mpr j) m
    v.gen v.visible u r (fun I g' _ => hf _ b I g')

end IU13B2.Dyadic.InternalTree.Loom
