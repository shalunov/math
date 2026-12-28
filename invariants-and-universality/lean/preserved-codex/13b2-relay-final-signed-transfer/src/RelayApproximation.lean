import RelayAmbient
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

def preparedQuery (V : ZFCModel.{0}) (H P L : V.obj) (φ : Formula) (A : V.obj) :=
  querySets V H P L (posOrNeg V φ) A ∧ localQueries V H P L φ A

theorem prepared_queries (h : Universe V k χ H) (p : V.mem P H) (L : V.obj) (forms : List Formula) :
    Enough V H (fun A => ∀ φ ∈ forms, preparedQuery V H P L φ A) := by
  induction forms with
  | nil => exact Enough.base fun _ _ _ i => (List.not_mem_nil i).elim
  | cons φ fs ih =>
    apply (((queries h p L (posOrNeg V φ) (dPosOrNeg V φ)).both
      (enough_queries h p L φ)).both ih).apply
    intro A _ d ψ i
    rcases List.mem_cons.mp i with rfl|e
    · exact d.1
    exact d.2 ψ e

theorem appears_fixed (M : Presentation O) (g : LocalFilter V M.carrier M.edges A G)
    (a : querySets V H M.carrier M.edges (posOrNeg V φ) A)
    (b : V.mem t A) (m : p ∈ G) :
    ∃ q ∈ G, Refines O q p ∧
      ∀ I, Generic O I → q ∈ I → (appeared M H I t φ ↔ appeared M H G t φ) := by
  obtain ⟨u,j,v⟩ := query_hit M g a b (local_decide M φ H t)
  obtain ⟨q,d,x,y⟩ := g.directed _ m _ j
  refine ⟨q,d,(M.edge _ _).mp x,?_⟩
  have l := (M.edge _ _).mp y
  intro I k n
  have s := k.weaker _ n _ l
  rcases v with w|w
  · exact ⟨fun _ => ⟨_,j,w⟩,fun _ => ⟨_,s,w⟩⟩
  constructor
  · rintro ⟨r,e,z⟩
    obtain ⟨_,_,i,b⟩ := k.directed _ s _ e
    exact (w _ ((M.edge _ _).mpr i) (lower_force M b z)).elim
  rintro ⟨r,e,z⟩
  obtain ⟨_,_,i,b⟩ := g.directed _ j _ e
  exact (w _ i (lower_force M ((M.edge _ _).mp b) z)).elim

theorem NameSlice.approximate (h : NameSlice M H A U f forms G)
    (un : Universe V k χ H) (p₀ : V.mem M.carrier H) (c : V.Product H M.carrier Z)
    (d : V.Product U U D) (vis : Visible e G₀ (ownFilter V A f G))
    (w : preparedQuery V H M.carrier M.edges φ A)
    (r : ∀ i, V.mem (r₀ i) A) (m : p ∈ G) :
    ∃ q ∈ G, Refines O q p ∧ ∀ I, ∀ g : Generic O I, q ∈ I →
      (Sat (extension M g) (g.name Z) (g.name ∘ r₀) φ ↔
       Sat E (interpret E G₀ (e.j D)) (localValue e G₀ f ∘ r₀) φ) := by
  obtain ⟨t,b,j⟩ := tuple h.c.hull.pairs (width φ) r₀ r
  obtain ⟨q,l,v,a⟩ := appears_fixed M h.gen w.1 b m
  have sub := h.c.hull.inside
  exact ⟨_,l,v,fun I g z =>
    (ambient_truth M g un p₀ c j (sub _ b) (fun i => sub _ (r i))).symm.trans
      ((a I g z).trans (h.truth vis d w.2 j b r))⟩

end IU13B2.Dyadic.InternalTree.Loom
