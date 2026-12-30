import RelayLineHausdorff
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

structure linePlot (V : ZFCModel.{0}) (Y b H f g w : V.obj) : Prop where
  map : V.Map w (C V) H
  left : V.Map f (C V) (C V)
  right : V.Map g (C V) (C V)
  loc₁ : localWords V f
  loc₂ : localWords V g
  rule : ∀ t, V.mem t (C V) → V.app w t = V.ordered (V.app b (V.app f t)) (V.app b (V.app g t))
  values : ∀ t, V.mem t (C V) → V.mem (V.app b (V.app f t)) Y ∧ V.mem (V.app b (V.app g t)) Y

theorem linePlot.make (h : lineModel V X b Y) (u : V.Product Y Y H)
    (a : V.Map f (C V) (C V)) (c : V.Map g (C V) (C V)) (d : localWords V f)
    (e : localWords V g) (p : ∀ t, V.mem t (C V) →
      V.mem (V.app b (V.app f t)) Y ∧ V.mem (V.app b (V.app g t)) Y) :
    ∃ w, linePlot V Y b H f g w := by
  obtain ⟨_,r⟩ := V.relate (C V) H (push f (push g (V.env b)))
    (fun s => ∃ x y i j, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) (s 0) y ∧
      V.atPair (s 4) x i ∧ V.atPair (s 4) y j ∧ s 1 = V.ordered i j) (by int16410)
  change V.Rel (C V) H _ (fun t z => ∃ x y i j, V.atPair f t x ∧ V.atPair g t y ∧
    V.atPair b x i ∧ V.atPair b y j ∧ z = V.ordered i j) at r
  obtain ⟨w,m,l⟩ := select r (fun t n => ⟨_,(product_entry u _ _).mpr (p _ n),
    _,_,_,_,(a.2 _ n).2,(c.2 _ n).2,(h.1.map.2 _ (a.2 _ n).1).2,(h.1.map.2 _ (c.2 _ n).1).2,rfl⟩)
  refine ⟨w,m,a,c,d,e,?_,p⟩
  intro t n
  obtain ⟨_,_,_,_,i,j,r₁,r₂,z⟩ := l _ n
  rw [map_at a i,map_at c j,map_at h.1.map r₁,map_at h.1.map r₂,z]

theorem linePlot.split (h : lineModel V X b Y) (u : V.Product Y Y H)
    (p : linePlot V Y b H f g w) (s : ∀ A, linePlaneOpen V H b A → V.mem A S) :
    splitsLocally V S w := by
  intro x y i j n
  rw [p.rule _ i,p.rule _ j] at n
  by_cases d : V.app b (V.app f x) = V.app b (V.app f y)
  · have d' : V.app b (V.app g x) ≠ V.app b (V.app g y) := fun q => n (by rw [d,q])
    obtain ⟨A,k,o,m,a,c⟩ := h.neighborhood (p.right.2 _ i).1 (p.right.2 _ j).1 (p.values _ i).2 d'
    obtain ⟨B,t⟩ := V.cartesian Y A
    obtain ⟨r,e,l⟩ := p.loc₂ _ i _ m
    obtain ⟨r',e',l'⟩ := p.loc₂ _ j _ m
    obtain ⟨z,b₀,l₁,l₂⟩ := InternalTree.larger e e'
    refine ⟨_,_,s _ (line_rectangle u t h.open_all o),b₀,?_,?_⟩
    · intro v q h₀
      rw [p.rule _ q]
      exact (product_entry t _ _).mpr ⟨(p.values _ q).1,a _ (p.right.2 _ q).1
        (l _ q (InternalTree.shrink h₀ l₁))⟩
    intro v q h₀
    rw [p.rule _ q]
    exact fun t₀ => c _ (p.right.2 _ q).1 (l' _ q (InternalTree.shrink h₀ l₂))
      ((product_entry t _ _).mp t₀).2
  obtain ⟨A,k,o,m,a,c⟩ := h.neighborhood (p.left.2 _ i).1 (p.left.2 _ j).1 (p.values _ i).1 d
  obtain ⟨B,t⟩ := V.cartesian A Y
  obtain ⟨r,e,l⟩ := p.loc₁ _ i _ m
  obtain ⟨r',e',l'⟩ := p.loc₁ _ j _ m
  obtain ⟨z,b₀,l₁,l₂⟩ := InternalTree.larger e e'
  refine ⟨_,_,s _ (line_rectangle u t o h.open_all),b₀,?_,?_⟩
  · intro v q h₀
    rw [p.rule _ q]
    exact (product_entry t _ _).mpr ⟨a _ (p.left.2 _ q).1
      (l _ q (InternalTree.shrink h₀ l₁)),(p.values _ q).2⟩
  intro v q h₀
  rw [p.rule _ q]
  exact fun t₀ => c _ (p.left.2 _ q).1 (l' _ q (InternalTree.shrink h₀ l₂))
    ((product_entry t _ _).mp t₀).1

end IU13B2.Dyadic.InternalTree.Loom
