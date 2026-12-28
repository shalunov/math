import RelayFreshMarked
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

theorem old_columns [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (g : Generic (internalOrder sys.iter.orderOn) G) (v : vertical V A)
    {A' : (extension (Cross.graph sys.iter.orderOn) g).obj}
    (tests : ContinuousTests (extension (Cross.graph sys.iter.orderOn) g) A')
    (rel : ∀ x y, V.mem x (C V) → V.mem y (C V) →
      let M := Cross.graph sys.iter.orderOn
      V.atPair A x y ↔ (extension M g).atPair A' ((checkInclusion M g).j x) ((checkInclusion M g).j y)) :
    ∃ Q₀ R₀, ∃ s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty, (∃ N Y U S, Mounted s N Y U S) ∧
      ∃ D f, constraints V D ∧ V.Map f (C V) D ∧ jointReader sys A D f Q₀ R₀ := by
  let M := Cross.graph sys.iter.orderOn
  let e := checkInclusion M g
  obtain ⟨Q₀,l⟩ := cut_exists V P V.empty
  obtain ⟨R₀,r⟩ := cut_exists V P (V.succ V.empty)
  have y := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _
    (V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1)
  obtain ⟨s,_,_,_,_,m⟩ := mount sys y l r
  obtain ⟨_,v',_,_,onOld,tr⟩ := full_old_trace sys s m M g tests rel
  obtain ⟨X,Y,K,U,F,i,π,z,c,h,d,x₀,_⟩ := old_trace_point e (full_omega_one sys M g) tr
  obtain ⟨D,f,w,b,j⟩ := compile_joint c h K π
  have t := (joint_iff c h d j e A v' z).mp x₀
  have o (x) (l : V.mem x (C V)) : ∃ y, V.mem y (C V) ∧ e.j y = (extension M g).app v' (e.j x) := by
    obtain ⟨_,a,r₀,_⟩ := tr.2 _ l
    exact ⟨_,a,r₀⟩
  exact ⟨Q₀,R₀,s,⟨_,_,_,_,m⟩,D,f,w,b,
    signed_short sys s m v c h d j w b g ((graph_point e onOld o z).mp t)⟩

end IU13B2.Dyadic.InternalTree.Loom
