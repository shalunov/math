import RelayLineValues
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

def onCell (V : ZFCModel.{0}) (o e c p x y k : V.obj) :=
  ∃ u v a t l r, V.mem u c ∧ V.mem v c ∧ borders V o x k u v ∧
    stride V o e k a ∧ V.mem t c ∧ strips V o a x t ∧
    V.atPair p u l ∧ V.atPair p v r ∧ arcBits V o l r t y

theorem dOnCell (V : ZFCModel.{0}) (o e c p x y k : Nat) :
    V.D (fun s => onCell V (s o) (s e) (s c) (s p) (s x) (s y) (s k)) := by
  unfold onCell strips borders MatchesWord
  repeat first | apply dStride | apply dArcBits | apply D.atPair | apply D.atom |
    apply D.some | apply D.every | apply D.both | apply D.neg | apply D.imp | apply D.iff

theorem onCell.exists (p₀ : V.Map p (C V) (C V)) (x : V.obj) (m : V.mem k V.omega) :
    ∃ y, V.mem y (C V) ∧ onCell V V.omega V.empty (C V) p x y k := by
  obtain ⟨u,v,g,h,b⟩ := borders.make V x m
  obtain ⟨a,f⟩ := stride.exists m
  obtain ⟨t,r,d⟩ := strips.make f x
  obtain ⟨y,n,w⟩ := arcBits.make (p₀.2 _ g).1 (p₀.2 _ h).1 r
  exact ⟨y,n,u,v,a,t,_,_,g,h,b,f,r,d,(p₀.2 _ g).2,(p₀.2 _ h).2,w⟩

theorem onCell.read (p₀ : V.Map p (C V) (C V)) (a₀ : stride V V.omega V.empty k a)
    (m : V.mem u (C V)) (n : V.mem v (C V)) (b₀ : borders V V.omega x k u v)
    (h : onCell V V.omega V.empty (C V) p x y k) :
    ∃ t, V.mem t (C V) ∧ strips V V.omega a x t ∧
      arcBits V V.omega (V.app p u) (V.app p v) t y := by
  obtain ⟨u',v',a',t,l,r,g,c,d,e,i,f,z,w,s⟩ := h
  have eu := flatAfter.unique g m d.low b₀.low (bits_trans (bits_symm d.1) b₀.1)
  have ev := flatAfter.unique c n d.high b₀.high (bits_trans (bits_symm d.2.1) b₀.2.1)
  subst u' v'
  refine ⟨t,i,?_,by rw [map_at p₀ z,map_at p₀ w]; exact s⟩
  intro j b u₁ u₂
  rw [f.bits e u₁,e.same a₀ j u₁,map_at a₀.map u₂]

theorem borders.move (b : borders V V.omega x k u v) (e : MatchesWord V x y k) :
    borders V V.omega y k u v :=
  ⟨bits_trans (bits_symm e) b.1,bits_trans (bits_symm e) b.2.1,b.2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
