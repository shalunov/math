import RelayRankLanguage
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

structure SmallFragment (V : ZFCModel.{0}) (l : List Formula) (S H X A U f : V.obj) : Prop where
  c : Collapse V H A U f (l.map scopedFormula)
  transitive : V.isTrans (V.app f X)
  count : Count V (V.app f X)
  omega : V.mem V.omega (V.app f X)
  has : V.sub S A
  image : ∀ x, V.mem x S → V.mem (V.app f x) (V.app f X)
  agrees : ∀ φ ∈ l, ∀ s : Nat → V.obj, (∀ i, V.mem (s i) S) →
    (Sat V (V.app f X) (fun i => V.app f (s i)) φ ↔ φ.holds V.mem s)

theorem small_fragment (l : List Formula) (m : Count V S) :
    ∃ H X A U f, SmallFragment V l S H X A U f := by
  obtain ⟨B,b,q⟩ := joint_upper V S (V.pair V.omega V.omega)
  obtain ⟨X,p,w⟩ := reflects_pool V (l.flatMap universalParts) B
  obtain ⟨_,_,H,A,U,f,t,c,y,k⟩ := generated_collapse (l.map scopedFormula) [X] m
  have xx := k X (by simp)
  have sx : V.sub S X := fun _ d => p _ (b _ d)
  have n : V.mem V.omega X := p _ (q _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))
  refine ⟨H,X,A,U,f,c,?_,?_,?_,y,?_,?_⟩
  · intro z h x d
    obtain ⟨j,v,v₀,rfl⟩ := (c.graph.image xx).mp h
    obtain ⟨i,r,r₀,rfl⟩ := (c.graph.image v).mp d
    exact (c.graph.image xx).mpr ⟨_,r,w.1 _ v₀ _ r₀,rfl⟩
  · exact ZFCModel.trans (sub_bound (c.transitive _ (c.maps.1.2 _ xx).1)) c.count
  · exact (c.graph.image xx).mpr ⟨_,c.hull.nat,n,c.omega⟩
  · exact fun _ d => (c.graph.image xx).mpr ⟨_,y _ d,sx _ d,rfl⟩
  intro φ g s d
  refine (collapse_scoped c t.transitive xx (List.mem_map.mpr ⟨_,g,rfl⟩) s
      (fun i => y _ (d i))).trans (w.agree φ ?_ s (fun i => sx _ (d i)))
  exact fun ψ i => List.mem_flatMap.mpr ⟨_,g,i⟩

end IU13B2.Dyadic.InternalTree.Loom
