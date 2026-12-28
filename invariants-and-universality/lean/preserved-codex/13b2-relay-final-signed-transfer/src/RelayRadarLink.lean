import RelayRadarGenerics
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

def indicates (M : Presentation O) (_M' : Presentation O')
    (liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj) (R : V.obj) :=
  ∀ {B}, ∀ b : Generic O' B, ∀ p, V.mem p M.carrier →
    (p ∈ liftTo b ↔ ∃ q ∈ B, V.atPair R p q)

theorem missCone (M : Presentation O) (g : Generic O G) (h : q ∉ G) :
    ∃ r ∈ G, ¬ jointly O r q := by
  obtain ⟨A,t⟩ := V.cut M.carrier (push M.edges (V.env q))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  obtain ⟨r,i,j|j⟩ := g.ground A
  · exact (h (g.weaker _ i _ ((M.edge _ _).mp ((t _).mp j).2))).elim
  refine ⟨r,i,?_⟩
  rintro ⟨s,l,m⟩
  exact j s l ((t _).mpr ⟨(M.valid _).mpr l.1,(M.edge _ _).mpr m⟩)

theorem indicates.obliges_code [Countable V.obj] (h : indicates M M' liftTo R) :
    ∃ F, V.Rel M.carrier M'.carrier F (obliges O O' liftTo) := by
  obtain ⟨F,d⟩ := V.relate M.carrier M'.carrier (push M'.carrier (push M'.edges (V.env R)))
    (fun s => ∀ t, V.mem t (s 2) → V.atPair (s 4) (s 0) t →
      ∀ w, V.atPair (s 3) w t → ∃ u, V.atPair (s 3) u w ∧ V.atPair (s 3) u (s 1)) (by int16410)
  refine ⟨F,d.1,?_⟩
  intro p q k l
  refine (d.2 _ _ k l).trans ?_
  constructor
  · intro m
    refine ⟨(M.valid _).mp k,(M'.valid _).mp l,?_⟩
    intro B b i
    obtain ⟨v,vb,r⟩ := (h b p k).mp i
    by_contra n
    obtain ⟨t,tb,z⟩ := missCone M' b n
    obtain ⟨w,wb,wv,wt⟩ := b.directed _ vb _ tb
    obtain ⟨u,a,c⟩ := m v ((M'.valid _).mpr (b.valid _ vb)) r w ((M'.edge _ _).mpr wv)
    exact z ⟨u,((M'.edge _ _).mp a).trans wt,(M'.edge _ _).mp c⟩
  intro m v _ r t l₀
  have tv := (M'.edge _ _).mp l₀
  obtain ⟨B,b,tb⟩ := generate O' tv.1
  have vb := b.weaker _ tb _ tv
  obtain ⟨_,_,s,u⟩ := b.directed _ tb _ (m.2.2 b ((h b _ k).mpr ⟨v,vb,r⟩))
  exact ⟨_,(M'.edge _ _).mpr s,(M'.edge _ _).mpr u⟩

end IU13B2.Dyadic.InternalTree.Loom
