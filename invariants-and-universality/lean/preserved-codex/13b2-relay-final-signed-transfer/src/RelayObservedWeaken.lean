import RelayObservedEdges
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

def coupledSlot (e : Inclusion V E) (X Y T D x z : V.obj) (G I : Set V.obj)
    (B : E.obj) :=
  ∃ Q R, Cut V X x Q ∧ Cut V Y z R ∧
  ∃ O O' : IU11121.Forcing.Order V.toSets,
    ∃ M : Presentation O, ∃ M' : Presentation O',
    ∃ g : Generic O (segment V G Q), ∃ b : Generic O' (segment V I R),
    ∃ W : Stock (extension M g), ∃ U : Stock (extension M' b),
      DyadicTables T D x M g W ∧ OpenValues e B z M' b U ∧
      reveals V (segment V G Q) (segment V I R) ∧ reveals V (segment V I R) (segment V G Q)

variable {B' F' : E.obj}

theorem Traced.weaker (tr : Traced e X f i B' F' G) (act : Actual e Y j B' I)
    (h : hasEdges V X L T D f)
    (m : ∀ x z, V.mem x i → V.atPair f x z → coupledSlot e X Y T D x z G I B')
    (k : p ∈ G) (r : V.mem q X) (v : V.atPair L p q) : q ∈ G := by
  apply tr.enter r
  intro x w z t u _
  obtain ⟨v',r',b,c,d,h₀,h₁,y⟩ := h _ _ _ _ (tr.inside k) r v t ⟨_,u⟩
  obtain ⟨Q,R,l,l',O,O',M,M',g,b',W,U,a',n,o,s⟩ := m x z (tr.caps _ r _ ⟨_,t⟩) u
  have ref : r' ∈ segment V G Q := ⟨tr.prefix k c d,(l _).mpr ⟨c,prefix_early d⟩⟩
  obtain ⟨A,w₀⟩ := visible_segment tr.seen Q
  obtain ⟨B,w₁⟩ := visible_segment act.seen R
  exact open_through M g b' U e n o s ⟨A,visible_cut e tr.seen w₀ (fun _ i => tr.inside i) l,w₀⟩
    a' ⟨_,ref,h₀⟩ ⟨_,ref,h₁⟩ (y.imp_right (fun f₀ => ⟨_,ref,f₀⟩))
    ⟨B,visible_cut e act.seen w₁ act.sub l',w₁⟩ (tr.answer k b u)

end IU13B2.Dyadic.InternalTree.Loom
