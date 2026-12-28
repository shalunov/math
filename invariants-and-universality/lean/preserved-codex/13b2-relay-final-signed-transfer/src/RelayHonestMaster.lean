import RelayHonestRoute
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem reachesCut.present {o : OrderOn V Q L}
    (u : reachesCut V Q L A) (M : Presentation (internalOrder o)) :
    reachesCut V M.carrier M.edges A := by
  intro p h i
  obtain ⟨q,k,t,w⟩ := u _ ((M.valid _).mp h) i
  refine ⟨q,(M.edge _ _).mpr ⟨t,(M.valid _).mp h,k⟩,(M.valid _).mpr t,?_⟩
  intro D m n x a b
  have z : DenseOn V Q L D := by
    refine ⟨fun _ j => (M.valid _).mp (n.1 _ j),?_⟩
    intro p v
    obtain ⟨q,d,l⟩ := n.2 p ((M.valid _).mpr v)
    exact ⟨q,d,((M.edge _ _).mp l).2.2⟩
  obtain ⟨y,d,e,r,j,k₀,k₁⟩ := w D m z x ((M.valid _).mp a) ((M.edge _ _).mp b).2.2
  exact ⟨y,d,e,r,(M.valid _).mpr j,(M.edge _ _).mpr ⟨j,(M.valid _).mp a,k₀⟩,
    (M.edge _ _).mpr ⟨j,z.1 _ e,k₁⟩⟩

theorem full_sample (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (j : V.mem J V.omegaTwo) (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    {K : V.obj → Prop} (w : Needs V K) (s : Count V S) (l : List Formula) (params : List V.obj) :
    ∃ X A U f, InnerHull V l X A U f ∧ K A ∧ V.sub S A ∧ (∀ x ∈ params, V.mem x A) ∧
      reachesCut V M.carrier M.edges A := by
  obtain ⟨H,g,t⟩ := honest_route sys c j
  obtain ⟨X,A,U,f,h,⟨u,v⟩,k,m⟩ :=
    (w.both (needsRules V)).take l s (H :: g :: J :: params)
  refine ⟨X,A,U,f,h,u,k,fun x i => m _ (by simp [i]),?_⟩
  exact (t X A U f l h v (m H (by simp)) (m g (by simp)) (m J (by simp))).present M

end IU13B2.Dyadic.InternalTree.Loom
