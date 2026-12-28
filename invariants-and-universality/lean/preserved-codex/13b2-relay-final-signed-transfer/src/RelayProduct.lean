import RelayFormula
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

def productPoint : Formula :=
  ex (ex (both (.mem 1 5) (both (.mem 0 4) (IU11121.Forcing.Syntax.ordered 1 0 2))))

theorem product_point (h : V.isTrans H) (s : Nat → V.obj) (t : V.obj)
    (m : V.mem x H) (n : V.mem y H) (i : V.mem z H) :
    Sat V H (push z (push t (push y (push x s)))) productPoint ↔
      ∃ a b, V.mem a x ∧ V.mem b y ∧ z = V.ordered a b := by
  let r := push z (push t (push y (push x s)))
  have law (a b) (u : V.mem a H) (v : V.mem b H) :
      Sat V H (push b (push a r))
        (both (.mem 1 5) (both (.mem 0 4) (IU11121.Forcing.Syntax.ordered 1 0 2))) ↔
      V.mem a x ∧ V.mem b y ∧ z = V.ordered a b := by
    rw [inside_both,inside_both,inside_ordered h _ 1 0 2 u v i]
    rfl
  rw [productPoint,inside_ex]
  constructor
  · rintro ⟨a,u,k⟩
    obtain ⟨b,v,j⟩ := (inside_ex _ _ _ _).mp k
    exact ⟨_,_,(law _ _ u v).mp j⟩
  rintro ⟨a,b,u,v,j⟩
  have l := h _ m _ u
  have q := h _ n _ v
  exact ⟨_,l,(inside_ex _ _ _ _).mpr ⟨_,q,(law _ _ l q).mpr ⟨u,v,j⟩⟩⟩

theorem product_sentence (h : V.isTrans H) (p : pairClosed V H) (s : Nat → V.obj) :
    Sat V H s productSentence ↔
    ∀ x y, V.mem x H → V.mem y H → ∃ t, V.mem t H ∧ V.Product x y t := by
  have step (x y t z) (m : V.mem x H) (n : V.mem y H) (i : V.mem z H) :
      Sat V H (push z (push t (push y (push x s)))) (iffF (.mem 0 1) productPoint) ↔
      (V.mem z t ↔ ∃ a b, V.mem a x ∧ V.mem b y ∧ z = V.ordered a b) :=
    (inside_iff _ _ _ _ _).trans (iff_congr Iff.rfl (product_point h s t m n i))
  constructor
  · intro k x y m n
    obtain ⟨t,l,w⟩ := (inside_ex _ _ _ _).mp (k x m y n)
    refine ⟨_,l,fun z => ⟨fun e => ((step _ _ _ z m n (h _ l _ e)).mp (w _ (h _ l _ e))).mp e,?_⟩⟩
    rintro ⟨a,b,u,v,rfl⟩
    have e := h _ m _ u
    have j := p _ _ (p _ _ e e) (p _ _ e (h _ n _ v))
    exact ((step _ _ t _ m n j).mp (w _ j)).mpr ⟨_,_,u,v,rfl⟩
  intro k x m y n
  obtain ⟨t,l,z⟩ := k x y m n
  exact (inside_ex _ _ _ _).mpr ⟨_,l,fun i a => (step _ _ t i m n a).mpr (z _)⟩

def algebraSentence : Formula := both pairSentence (both joinSentence productSentence)

theorem algebra_sentence (h : V.isTrans H) (s : Nat → V.obj) :
    Sat V H s algebraSentence ↔ SetAlgebra V H := by
  rw [algebraSentence,inside_both,inside_both,pair_sentence h,join_sentence h]
  constructor
  · rintro ⟨p,j,t⟩
    exact ⟨h,fun {_ _} => p _ _,fun {_} => j _,fun {_ _} => (product_sentence h p s).mp t _ _⟩
  intro a
  have p : pairClosed V H := fun _ _ => a.pair
  exact ⟨p,fun _ => a.join,(product_sentence h p s).mpr (fun _ _ => a.product)⟩

end IU13B2.Dyadic.InternalTree.Loom
