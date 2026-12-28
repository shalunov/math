import RiseProfile
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

theorem bit_transport (it : Iteration V P L T D₀) (b' : Bool) (a₀ : V.mem a Y)
    (i₀ : V.mem i V.omega) (_m : V.Map f V.omega A) (l : V.Map g V.omega B)
    (y : BitPart V θ₀ b' P L Γ V.omega Y f U) (z : BitPart V θ₀ b' P L Γ V.omega Y g U)
    (d : Doubles V f g p q) (e : Doubles V f g t u)
    (q₀ : V.mem q P) (k : V.atPair p a x) (h : V.atPair q a v) :
    (if b' then Yes V θ₀ Γ a x i t else No V θ₀ P L Γ a x i t) →
      (if b' then Yes V θ₀ Γ a v i u else No V θ₀ P L Γ a v i u) := by
  intro w
  obtain ⟨n,n₀,n₁⟩ := d
  obtain ⟨j,j₀,j₁⟩ := e
  let z' := V.ordered (V.ordered a n) (V.ordered j i)
  have c : Quad V z' a n j i := ⟨_,_,rfl,rfl,rfl⟩
  have s := (y _).mpr ⟨_,_,_,_,_,_,_,c,a₀,i₀,n₀,j₀,k,w⟩
  obtain ⟨_,_,_,_,_,_,_,c',_,_,t₁,t₂,t₃,t₄⟩ := (z _).mp s
  obtain ⟨rfl,rfl,rfl,rfl⟩ := quad_eq c c'
  obtain rfl := (map_at l n₁).symm.trans (map_at l t₁)
  obtain rfl := (map_at l j₁).symm.trans (map_at l t₂)
  obtain rfl := ((it.conditions _).mp q₀).1.2.1 _ _ _ h t₃
  exact t₄

theorem row_transport (b' : Bool) (a₀ : V.mem a Y) (l : V.Map g V.omega B)
    (y : RowPart V b' Y f U) (z : RowPart V b' Y g U) (d : Doubles V f g p q) :
    (if b' then early V p a else support V p a) → (if b' then early V q a else support V q a) := by
  intro r
  obtain ⟨n,n₀,n₁⟩ := d
  obtain ⟨_,_,_,c,_,t,e⟩ := (z _).mp ((y _).mpr ⟨_,_,_,rfl,a₀,n₀,r⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) c
  obtain rfl := (map_at l n₁).symm.trans (map_at l t)
  exact e

theorem reflected_profile (it : Iteration V P L T D₀) (m : V.Map f V.omega A) (l : V.Map g V.omega B)
    (w : V.Onto f V.omega A)
    (x : Profile V θ₀ P L Γ V.omega A f β n Z)
    (y : Profile V θ₀ P L Γ V.omega B g β k Z) :
    n = k ∧ Mirrors V θ₀ P L Γ A B f g β := by
  obtain ⟨_,_,_,_,_,_,_,_,_,c,rfl,rfl,rfl,h,u,d,e,z,t⟩ := x
  obtain ⟨_,_,_,_,_,_,_,_,_,c',rfl,rfl,rfl,h',u',d',e',z',t'⟩ := y
  obtain ⟨rfl,rfl,rfl,j⟩ := quad_eq c c'
  obtain ⟨j₀,j₁⟩ := ordered_inj (M := V) j
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) j₀
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) j₁
  refine ⟨rfl,?_,?_⟩
  · intro p i v
    obtain ⟨n,n₀,rfl⟩ := w _ i
    obtain ⟨q,a,b⟩ := (u' _).mp ((u _).mpr ⟨_,(m.2 _ n₀).2,v⟩)
    exact ⟨_,⟨_,(m.2 _ n₀).2,a⟩,b⟩
  intro a i v
  have a₀ := (h' _).mpr ⟨v,i⟩
  refine ⟨((h _).mp a₀).1,?_⟩
  intro p q s _ q₀
  obtain ⟨n,f₀,g₀⟩ := s
  refine ⟨row_transport true a₀ l d d' ⟨_,f₀,g₀⟩,
    row_transport false a₀ m e' e ⟨_,g₀,f₀⟩,?_⟩
  intro x y px qy t₅ u₅ k j v
  exact ⟨bit_transport it true a₀ v m l z z' ⟨_,f₀,g₀⟩ j q₀ px qy,
    bit_transport it false a₀ v m l t t' ⟨_,f₀,g₀⟩ j q₀ px qy⟩

end IU13B2.Dyadic.InternalTree.Rise
