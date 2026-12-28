import IU13BPriorDescribe

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

variable {N₀ N₁ : ZFCModel.{0}} {e : Inclusion V N₀} {I₀ : N₀.obj} 

theorem carry_cut [Countable V.obj] [Countable N₀.obj]
    (it : Iteration V P L T D) (i : V.mem a V.omegaTwo) (ha : V.sub a k)
    (hk : V.mem k V.omegaTwo) (lo : Cut V P a Q) (hi : Cut V P k J)
    (g : Generic (internalOrder (cut_order it.orderOn hi)) G)
    (vis : Visible e I₀ (segment V G Q)) (pg : p ∈ G) :
    ∃ (N₁ : ZFCModel.{0}) (j : Inclusion N₀ N₁) (F : Set V.obj) (I₁ : N₁.obj),
      Countable N₁.obj ∧ Generic (internalOrder (cut_order it.orderOn hi)) F ∧ p ∈ F ∧
      segment V G Q = segment V F Q ∧ Visible (compose e j) I₁ F := by
  obtain ⟨Y,y,rfl⟩ := enlarge_filter it hk hi g
  rw [segment_twice lo hi ha] at vis
  have h := segment_generic it i lo y
  have ok := Tail.inside it.orderOn it.projections i lo y rfl _ pg.1
  obtain ⟨N₁,j,Z,I₁,c,z,q,b,v⟩ := corridor it.orderOn it.projections i lo h vis ok
  obtain ⟨J₁,l⟩ := PrefixFilter.viewed v J
  have eq : Motion.View V J Z = segment V Z J := by ext; exact and_comm
  rw [eq] at l
  exact ⟨_,j,_,J₁,c,segment_generic it hk hi z,⟨q,pg.2⟩,
    (segment_twice lo hi ha).trans (b.trans (segment_twice lo hi ha).symm),l⟩

end IU13B1.Prior
