import RelayRadarLink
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

theorem indicates.enters_code [Countable V.obj] (h : indicates M M' liftTo R) :
    ∃ T, V.Rel M'.carrier M.carrier T (enters O O' liftTo) := by
  obtain ⟨T,d⟩ := V.relate M'.carrier M.carrier (push M'.edges (V.env R))
    (fun s => ∀ t, V.atPair (s 2) t (s 0) →
      ∃ v u, V.atPair (s 3) (s 1) v ∧ V.atPair (s 2) u v ∧ V.atPair (s 2) u t) (by int16410)
  refine ⟨T,d.1,?_⟩
  intro q p l k
  refine (d.2 _ _ l k).trans ?_
  constructor
  · intro m
    refine ⟨(M'.valid _).mp l,(M.valid _).mp k,?_⟩
    intro B b i
    apply (h b p k).mpr
    obtain ⟨A,t⟩ := V.cut M'.carrier (push R (push p (V.env M'.edges)))
      (fun s => ∃ v, V.atPair (s 1) (s 2) v ∧ V.atPair (s 3) (s 0) v) (by int16410)
    obtain ⟨v,j,y|y⟩ := b.ground A
    · obtain ⟨_,w,u,r⟩ := (t _).mp y
      exact ⟨w,b.weaker _ j _ ((M'.edge _ _).mp r),u⟩
    obtain ⟨w,_,wv,wq⟩ := b.directed _ j _ i
    obtain ⟨x,z,u,r,f⟩ := m w ((M'.edge _ _).mpr wq)
    have a := (M'.edge _ _).mp f
    exact (y z (a.trans wv) ((t _).mpr ⟨(M'.valid _).mpr a.1,x,u,r⟩)).elim
  intro m v r
  have a := (M'.edge _ _).mp r
  obtain ⟨B,b,vb⟩ := generate O' a.1
  obtain ⟨w,i,z⟩ := (h b _ k).mp (m.2.2 b (b.weaker _ vb _ a))
  obtain ⟨_,_,s,u⟩ := b.directed _ i _ vb
  exact ⟨_,_,z,(M'.edge _ _).mpr s,(M'.edge _ _).mpr u⟩

theorem Switch.revealed [Countable V.obj] (d : Switch O O' liftTo goBack)
    (n : indicates M M' liftTo R) (b : Generic O' I) :
    reveals V I (liftTo b) ∧ reveals V (liftTo b) I := by
  obtain ⟨F,u⟩ := n.obliges_code
  obtain ⟨T,k⟩ := n.enters_code
  have g := d.out_generic M M' k b
  constructor
  · refine reveals_of_rows u ?_
    intro p
    constructor
    · exact fun i => ⟨(M.valid _).mpr (g.valid _ i),fun _ _ l => l.2.2 b i⟩
    rintro ⟨y,s⟩
    have a := (M.valid _).mp y
    obtain ⟨q,j,m,_⟩ := d.exact _ a
    exact (m b).mpr (s _ ((M'.valid _).mpr j) ⟨a,j,fun {_} t w => (m t).mp w⟩)
  refine reveals_up (L := M'.edges) u (fun _ i => (M.valid _).mpr (g.valid _ i)) ?_
  intro q
  constructor
  · intro i
    have y := (M'.valid _).mpr (b.valid _ i)
    obtain ⟨p,l,w⟩ := (show q ∈ pullbackBy O O' liftTo (liftTo b) from by rw [(d.inverse M M' k u).2 b]; exact i)
    exact ⟨y,p,l,q,y,w,(graph_order M').refl _ y⟩
  rintro ⟨_,_,l,_,_,w,r⟩
  exact b.weaker _ (w.2.2 b l) _ ((M'.edge _ _).mp r)

end IU13B2.Dyadic.InternalTree.Loom
