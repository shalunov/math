import RelayRadarRefine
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

theorem Switch.out_generic [Countable V.obj] (d : Switch O O' liftTo goBack)
    (M : Presentation O) (M' : Presentation O')
    (n : V.Rel M'.carrier M.carrier T (enters O O' liftTo)) (b : Generic O' I) :
    Generic O (liftTo b) := by
  refine generic_joint M d.non (fun _ h => (d.forward b _ h).1)
    (fun _ h => (d.forward b _ h).2) (fun _ h _ k => d.compatible b h k) ?_
  intro D k
  obtain ⟨_,j,p,l,h⟩ := switch_meets M' b n k.1 (fun _ i => d.refine_forward M k i)
  exact ⟨p,l,h.2.2 b j⟩

theorem Switch.in_generic [Countable V.obj] (d : Switch O O' liftTo goBack)
    (M : Presentation O) (M' : Presentation O')
    (n : V.Rel M.carrier M'.carrier F (obliges O O' liftTo)) (g : Generic O G) :
    Generic O' (pullbackBy O O' liftTo G) := by
  obtain ⟨p,i⟩ := d.non
  obtain ⟨q,r,_⟩ := d.exact _ i
  refine generic_joint M' ⟨q,r⟩ (fun _ ⟨_,_,h⟩ => h.2.1) ?_ ?_ ?_
  · rintro y ⟨x,h,k⟩ z m
    exact ⟨x,h,k.1,m.2.1,fun {_} b l => b.weaker _ (k.2.2 b l) _ m⟩
  · rintro y ⟨x,h,k⟩ z ⟨v,h',k'⟩
    obtain ⟨t,j,tx,tv⟩ := g.directed _ h _ h'
    obtain ⟨_,b,w⟩ := d.validHit (g.valid _ j)
    have l := (d.forward b _ w).2
    obtain ⟨_,_,e,a⟩ := b.directed _ (k.2.2 b (l x tx)) _ (k'.2.2 b (l v tv))
    exact ⟨_,e,a⟩
  intro D k
  obtain ⟨x,j,y,l,h⟩ := switch_meets M g n k.1 (fun _ a => d.refine_back M' k a)
  exact ⟨y,l,x,j,h⟩

theorem generic_eq (M : Presentation O) (g : Generic O G) (b : Generic O I)
    (incl : G ⊆ I) : G = I := by
  apply Set.Subset.antisymm incl
  intro p h
  obtain ⟨A,t⟩ := V.cut M.carrier (push M.edges (V.env p))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  obtain ⟨q,i,j|j⟩ := g.ground A
  · exact g.weaker _ i _ ((M.edge _ _).mp ((t _).mp j).2)
  obtain ⟨r,l,w,z⟩ := b.directed _ (incl i) _ h
  exact (j r w ((t _).mpr ⟨(M.valid _).mpr (b.valid _ l),(M.edge _ _).mpr z⟩)).elim

theorem Switch.inverse [Countable V.obj] (d : Switch O O' liftTo goBack)
    (M : Presentation O) (M' : Presentation O')
    (n : V.Rel M'.carrier M.carrier T (enters O O' liftTo))
    (u : V.Rel M.carrier M'.carrier F (obliges O O' liftTo)) :
    (∀ {G}, ∀ g : Generic O G, liftTo (d.in_generic M M' u g) = G) ∧
    ∀ {I}, ∀ b : Generic O' I, pullbackBy O O' liftTo (liftTo b) = I := by
  constructor
  · intro G g
    symm
    have r := d.in_generic M M' u g
    apply generic_eq M g (d.out_generic M M' n r)
    intro p h
    obtain ⟨q,k,l,_⟩ := d.exact _ (g.valid _ h)
    exact (l r).mpr ⟨p,h,g.valid _ h,k,fun {_} b t => (l b).mp t⟩
  intro I b
  apply generic_eq M' (d.in_generic M M' u (d.out_generic M M' n b)) b
  rintro q ⟨_,i,j⟩
  exact j.2.2 b i

end IU13B2.Dyadic.InternalTree.Loom
