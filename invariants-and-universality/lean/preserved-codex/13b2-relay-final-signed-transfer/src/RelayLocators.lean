import RelaySheet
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

theorem located_in (s : Cross.Stage V P L T D₀ Q R a)
    (i : Located V a R R X p v u) : V.mem v (V.sUnion (V.sUnion (V.sUnion R))) ∧ V.mem u P := by
  have m : V.atPair (V.sUnion R) a v := (V.laws.union_spec _ _).mpr ⟨_,i.1,i.2.2.2.1⟩
  exact ⟨second_component m,prefix_condition s.it ((s.right _).mp i.1).1
    (ord_mem V.laws.omegaTwo_spec.1.1 s.here) i.2.2.2.2⟩

theorem sheet_in (s : Cross.Stage V P L T D₀ Q R a)
    (h : Universe V k χ H) (i : V.mem P H) (j : V.mem R H) (X : V.obj) :
    ∃ N, V.mem N H ∧ Rise.Sheet V a R R X N := by
  let B := V.sUnion (V.sUnion (V.sUnion R))
  obtain ⟨N,l⟩ := V.relate B P (push a (push R (V.env X)))
    (fun r => ∃ x, Located V (r 2) (r 3) (r 3) (r 4) x (r 0) (r 1)) (by apply D.some; apply dLocated)
  change V.Rel B P N (fun x y => ∃ z, Located V a R R X z x y) at l
  obtain ⟨_,q⟩ := V.cartesian B P
  have z := InternalTree.small_product h
    (InternalTree.small_union h (InternalTree.small_union h (InternalTree.small_union h j))) i q
  refine ⟨_,h.subset z (fun _ t => (q _).mpr (l.1 _ t)),?_⟩
  intro v u
  constructor
  · intro m
    obtain ⟨_,_,b,c,e⟩ := l.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact (l.2 _ _ b c).mp m
  rintro ⟨_,d⟩
  obtain ⟨b,p⟩ := located_in s d
  exact (l.2 _ _ b p).mpr ⟨_,d⟩

noncomputable def sheetRequests := asks ciDrawn ++ asks ciLocatedAt

theorem old_sheet (s : Cross.Stage V P L T D₀ Q R a)
    (c : Collapse V H A U f forms) (h : Universe V k χ H)
    (l : ∀ φ ∈ sheetRequests, φ ∈ forms)
    (i : V.mem P A) (j : V.mem R A) (d : V.mem a A) (x : V.mem X A) :
    ∃ N, V.mem N A ∧ Rise.Sheet V a R R X N ∧
      ∀ v u, V.mem v A → V.mem u A → V.atPair N v u →
        ∃ p, V.mem p A ∧ Located V a R R X p v u := by
  have r := c.hull.inside _ j
  have p₀ := c.hull.inside _ i
  obtain ⟨N,n,y⟩ := sheet_in s h p₀ r X
  obtain ⟨B,b,t⟩ := obtain_old c h.transitive ciDrawn
    (fun _ m => l _ (List.mem_append_left _ m))
    (push a (push R (V.env X))) (in_push _ (in_push _ (fun _ => x) j) d) (by
      refine ⟨N,n,?_⟩
      intro v _ u _
      exact (y _ _).trans ⟨fun ⟨_,m⟩ => ⟨_,h.transitive _ r _ m.1,m⟩,fun ⟨_,_,m⟩ => ⟨_,m⟩⟩)
  change drawnSheet V H a R X B at t
  refine ⟨B,b,?_,?_⟩
  · intro v u
    constructor
    · intro z
      obtain ⟨a₀,b₀⟩ := entry_inside h.transitive (c.hull.inside _ b) z
      obtain ⟨_,_,m⟩ := (t _ a₀ _ b₀).mp z
      exact ⟨_,m⟩
    rintro ⟨_,m⟩
    obtain ⟨y₀,z₀⟩ := located_in s m
    exact (t _ (h.transitive _ (InternalTree.small_union h (InternalTree.small_union h
      (InternalTree.small_union h r))) _ y₀) _ (h.transitive _ p₀ _ z₀)).mpr
      ⟨_,h.transitive _ r _ m.1,m⟩
  intro v u v₀ u₀ z
  exact obtain_old c h.transitive ciLocatedAt (fun _ m => l _ (List.mem_append_right _ m))
    (push a (push R (push X (push v (V.env u)))))
    (in_push _ (in_push _ (in_push _ (in_push _ (fun _ => u₀) v₀) x) j) d)
    ((t _ (c.hull.inside _ v₀) _ (c.hull.inside _ u₀)).mp z)

end IU13B2.Dyadic.InternalTree.Loom
