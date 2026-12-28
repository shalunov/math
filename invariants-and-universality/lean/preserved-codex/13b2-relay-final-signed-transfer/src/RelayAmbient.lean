import RelayModel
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

theorem ambient_semantics (M : Presentation O) (g : Generic O G)
    (c : V.Product H M.carrier Z) : NameSemantics M H G (extension M g) g.name (g.name Z) := by
  constructor
  · intro z
    change g.mem z (g.name Z) ↔ _
    refine (g.members z Z).trans ?_
    constructor
    · rintro ⟨x,p,_,m,rfl⟩
      exact ⟨x,((product_entry c _ _).mp m).1,rfl⟩
    rintro ⟨x,m,rfl⟩
    obtain ⟨p,j⟩ := g.nonempty
    exact ⟨x,p,j,(product_entry c _ _).mpr ⟨m,(M.valid _).mpr (g.valid _ j)⟩,rfl⟩
  · intro x y _ _
    exact (exists_congr fun p => and_congr_right fun i => match_iff M (g.valid p i)).trans
      g.name_eq.symm
  intro x y _ _
  change locallyFound M G x y ↔ Member O G x y
  exact exists_congr fun p => and_congr_right fun i => seek_at M (g.valid p i)

theorem ambient_filter (M : Presentation O) (g : Generic O G)
    (h : V.isTrans H) (i : V.mem M.carrier H) : LocalFilter V M.carrier M.edges H G := by
  have inside (p) (j : p ∈ G) := (M.valid _).mpr (g.valid p j)
  refine ⟨fun p j => ⟨h _ i _ (inside p j),inside p j⟩,g.nonempty,
    fun p a q _ _ r => g.weaker p a q ((M.edge _ _).mp r),?_,?_⟩
  · intro p a q b
    obtain ⟨r,u,m,n⟩ := g.directed _ a _ b
    exact ⟨_,u,(M.edge _ _).mpr m,(M.edge _ _).mpr n⟩
  intro D _ d
  obtain ⟨p,j,m⟩ := g.meets (d := D) (by
    intro p a
    obtain ⟨q,u,w⟩ := d.2 _ ((M.valid _).mpr a)
    exact ⟨_,u,(M.edge _ _).mp w⟩)
  exact ⟨_,j,h _ i _ (inside _ j),m⟩

theorem ambient_queries (h : Universe V k χ H) (p : V.mem P H) (L : V.obj) (φ : Formula) :
    localQueries V H P L φ H := by
  have sets (J : Ter V) (d : ∀ a b c i, V.D (fun s => J (s a) (s b) (s c) (s i))) :
      querySets V H P L J H := by
    intro x _
    obtain ⟨_,u⟩ := V.cut P (push H (push L (V.env x)))
      (fun e => J (e 1) (e 2) (e 3) (e 0)) (d 1 2 3 0)
    exact ⟨_,h.subset p (fun _ z => ((u _).mp z).1),u⟩
  have q (a) := sets (posOrNeg V a) (dPosOrNeg V a)
  induction φ with
  | eq | mem | bot => trivial
  | imp a b i j => exact ⟨q a,q b,i,j⟩
  | all a i => exact ⟨q a,sets (allOrCounter V a) (dAllOrCounter V a),fun _ _ _ _ v => v,i⟩

theorem ambient_truth (M : Presentation O) (g : Generic O G)
    (h : Universe V k χ H) (p : V.mem M.carrier H) (c : V.Product H M.carrier Z)
    (b : Binds V (width φ) t r₀) (m : V.mem t H) (r : ∀ i, V.mem (r₀ i) H) :
    appeared M H G t φ ↔ Sat (extension M g) (g.name Z) (g.name ∘ r₀) φ :=
  slice_truth M (ambient_filter M g h.transitive p) (fun _ i => i)
    (fun _ _ i j => h.ordered i j) (ambient_semantics M g c) (ambient_queries h p _ φ) b m r

end IU13B2.Dyadic.InternalTree.Loom
