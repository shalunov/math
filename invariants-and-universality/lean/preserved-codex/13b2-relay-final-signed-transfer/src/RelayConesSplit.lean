import RelayConesSlices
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

open IU11121.Hull

theorem gridSlice.map (h : SetAlgebra V U) (ω : V.mem V.omega U)
    (p : V.mem π U) (d : Grid V π) (q : admitsCut V U gridSlice) (r : V.mem i V.omega) :
    ∃ g, V.mem g U ∧ V.Map g V.omega V.omega ∧ V.InjOn g V.omega ∧
      ∀ j, V.mem j V.omega → Address V π i j (V.app g j) := by
  obtain ⟨T,m,t⟩ := h.product ω ω
  obtain ⟨g,k,y⟩ := q T m (push π (V.env i)) (by
    rintro (_|a)
    · exact p
    exact h.trans _ ω _ r)
  have entry (j k) (a : V.mem j V.omega) (b : V.mem k V.omega) :
      V.atPair g j k ↔ Address V π i j k := by
    have u := (t _).mpr ⟨j,k,a,b,rfl⟩
    exact (y _).trans ((and_iff_right u).trans
      (gridSlice.test h p (h.trans _ ω _ r) (h.trans _ ω _ a) (h.trans _ ω _ b) (h.trans _ m _ u)))
  have point (x) (w : V.mem x g) :
      ∃ j b, V.mem j V.omega ∧ V.mem b V.omega ∧ x = V.ordered j b ∧ Address V π i j b := by
    obtain ⟨j,b,a,l,rfl⟩ := (t _).mp ((y _).mp w).1
    exact ⟨_,_,a,l,rfl,(entry _ _ a l).mp w⟩
  have val (j b) (a : V.mem j V.omega) (l : V.mem b V.omega) (v : Address V π i j b) :
      V.app g j = b := by
    apply V.laws.application _ _ _ ((entry _ _ a l).mpr v)
    intro z s
    obtain ⟨_,_,_,_,e,u⟩ := point _ s
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨_,_,f,_⟩ := d
    exact (map_at f (address_iff.mp u)).symm.trans (map_at f (address_iff.mp v))
  have output (j) (a : V.mem j V.omega) : V.mem (V.app g j) V.omega ∧ Address V π i j (V.app g j) := by
    obtain ⟨b,l,u⟩ := d.total r a
    rw [val j b a l u]
    exact ⟨l,u⟩
  refine ⟨g,k,⟨?_,fun _ a => ⟨(output _ a).1,(entry _ _ a (output _ a).1).mpr
    (output _ a).2⟩⟩,?_,fun _ a => (output _ a).2⟩
  · intro x w
    obtain ⟨j,b,a,l,rfl,v⟩ := point _ w
    exact ⟨_,a,by rw [val j b a l v]⟩
  intro j k a b e
  have v := (output _ a).2
  rw [e] at v
  exact (d.unique v (output _ b).2).2

theorem gridSlice.split (h : SetAlgebra V U) (ω : V.mem V.omega U)
    (p : V.mem π U) (d : Grid V π) (q : admitsCut V U gridSlice) :
    splitData V U := by
  obtain ⟨f,a,b,c,t⟩ := gridSlice.map h ω p d q V.laws.infinity.1.1
  obtain ⟨g,i,j,k,u⟩ := gridSlice.map h ω p d q (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  refine ⟨_,_,a,i,b,j,c,k,?_⟩
  intro x y m n z
  have w := t _ m
  rw [z] at w
  exact zero_ne_one V (d.unique w (u _ n)).1

end IU13B2.Dyadic.InternalTree.Loom
