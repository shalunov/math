import RelayRowQuestions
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

theorem row_dense (o : OrderOn V P L)
    (c : ∀ t, V.mem t D ↔ V.mem t P ∧ rowDecision V P L X N t) :
    DenseOn V P L D := by
  refine ⟨fun _ i => ((c _).mp i).1,?_⟩
  intro t m
  by_cases r : ∃ s, V.mem s P ∧ V.atPair L s t ∧ nodeHit V P L X N s
  · obtain ⟨_,i,j,k⟩ := r
    exact ⟨_,(c _).mpr ⟨i,.inl k⟩,j⟩
  exact ⟨t,(c _).mpr ⟨m,.inr r⟩,o.refl _ m⟩

structure RowBoard (V : ZFCModel.{0}) (P L A : V.obj) (G : Set V.obj) : Prop where
  order : OrderOn V P L
  localG : LocalFilter V P L A G
  points : ∀ x, V.mem x A → ∃ S, V.mem S A ∧ ∀ t, V.mem t S ↔ t = x
  common : ∀ B x y, V.mem B A → V.mem x A → V.mem y A →
    ∃ S, V.mem S A ∧ ∀ t, V.mem t S ↔ V.mem t B ∧ V.atPair L t x ∧ V.atPair L t y
  decide : ∀ X N, V.mem X A → V.mem N A →
    (∃ t ∈ G, rowHit V X N t) ∨
    ∃ t ∈ G, ¬ ∃ s, V.mem s P ∧ V.atPair L s t ∧ nodeHit V P L X N s

theorem board_exists (c : Collapse V H A U f forms) (h : Universe V k χ H)
    (l : ∀ φ ∈ rowRequests, φ ∈ forms) (o : OrderOn V P L)
    (i : V.mem P A) (j : V.mem L A) (w : LocalFilter V P L A G) :
    RowBoard V P L A G := by
  refine ⟨o,w,?_,?_,?_⟩
  · intro x b
    have z := c.hull.inside _ b
    refine obtain_old c h.transitive ciPoint
      (fun _ y => l _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ y))))
      (V.env x) (fun _ => b) ⟨_,h.pair z z,?_⟩
    intro t
    exact (V.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))
  · intro B x y b m n
    obtain ⟨S,d⟩ := V.cut B (push L (push x (V.env y)))
      (fun s => V.atPair (s 1) (s 0) (s 2) ∧ V.atPair (s 1) (s 0) (s 3)) (by int16410)
    exact obtain_old c h.transitive ciCommonSet
      (fun _ e => l _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ e))))
      (push B (push L (push x (V.env y)))) (in_push _ (in_push _ (in_push _ (fun _ => n) m) j) b)
      ⟨_,h.subset (c.hull.inside _ b) (fun _ a => ((d _).mp a).1),d⟩
  intro X N b m
  obtain ⟨_,d⟩ := V.cut P (push P (push L (push X (V.env N))))
    (fun s => rowDecision V (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold rowDecision nodeHit rowHit; int16410)
  let a := push P (push L (push X (V.env N)))
  have y : ∀ n, V.mem (a n) A := in_push _ (in_push _ (in_push _ (fun _ => m) b) j) i
  obtain ⟨_,e,t⟩ := obtain_old c h.transitive ciRowDecisions
    (fun _ x => l _ (List.mem_append_left _ x)) a y
    ⟨_,h.subset (c.hull.inside _ i) (fun _ u => ((d _).mp u).1),d⟩
  obtain ⟨q,v,r,g⟩ := w.meets _ e (row_dense (X := X) (N := N) o t)
  rcases ((t _).mp g).2 with ⟨_,u,d⟩|k
  · obtain ⟨_,z,z₀,l',p⟩ := obtain_old c h.transitive ciRowWitness
      (fun _ x => l _ (List.mem_append_right _ (List.mem_append_left _ x)))
      (push P (push L (push X (push N (V.env q)))))
      (in_push _ (in_push _ (in_push _ (in_push _ (fun _ => r) m) b) j) i)
      ⟨_,h.transitive _ (c.hull.inside _ i) _ u,u,d⟩
    exact .inl ⟨_,w.weak _ v _ z z₀ l',p⟩
  exact .inr ⟨q,v,k⟩

end IU13B2.Dyadic.InternalTree.Loom
