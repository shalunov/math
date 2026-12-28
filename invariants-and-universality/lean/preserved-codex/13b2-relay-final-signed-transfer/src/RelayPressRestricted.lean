import RelayPressProbe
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

open IU13B1.Reflection

def among (V : ZFCModel.{0}) (A : V.obj) (l : List Formula) (π z x y : V.obj) (β : Prop) :=
  ∃ r D P L B c H i, ∃ s : Fin 24 → V.obj,
    V.mem r A ∧ V.mem D A ∧ V.mem c A ∧ V.mem H A ∧
    realProbe V l π z x y β r D P L B c H i s ∧ gridMatch V π r H (s 4)

theorem among_full (V : ZFCModel.{0}) (l : List Formula) (π z x y : V.obj) (β : Prop) :
    among V (C V) l π z x y β ↔ numericProbe V l π z x y β := by
  constructor
  · rintro ⟨r,D,P,L,B,c,H,i,s,_,_,_,_,m,g⟩
    exact ⟨r,D,P,L,B,c,H,i,s,m,g⟩
  rintro ⟨r,D,P,L,B,c,H,i,s,m,g⟩
  exact ⟨r,D,P,L,B,c,H,i,s,m.diagram.real,m.diagram.column.1,m.diagram.values.code,
    m.chart.1.1,m,g⟩

theorem among_exact (e : Inclusion V E) (A : V.obj) (l : List Formula)
    (π z x y : V.obj) (β : Prop) :
    among E (e.j A) l (e.j π) (e.j z) (e.j x) (e.j y) β ↔ among V A l π z x y β := by
  constructor
  · rintro ⟨r,D,P,L,B,c,H,i,s,u,v,w,j,m,g⟩
    obtain ⟨r,q,rfl⟩ := (e.members _ _).mp u
    obtain ⟨D,a,rfl⟩ := (e.members _ _).mp v
    obtain ⟨c,b,rfl⟩ := (e.members _ _).mp w
    obtain ⟨H,t,rfl⟩ := (e.members _ _).mp j
    obtain ⟨P,_,rfl⟩ := (e.members _ _).mp m.diagram.carrier
    obtain ⟨L,_,rfl⟩ := (e.members _ _).mp m.diagram.order
    obtain ⟨B,_,rfl⟩ := (digit e _).mp m.diagram.filter
    obtain ⟨i,_,rfl⟩ := (e.members _ _).mp m.omega
    choose k _ h using (fun j => (e.members _ _).mp (m.enters j))
    have y₀ : e.j ∘ k = s := funext h
    subst s
    exact ⟨r,D,P,L,B,c,H,i,k,q,a,b,t,(oldProbe e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp m,
      (oldGridMatch e _ _ _ _).mp g⟩
  rintro ⟨r,D,P,L,B,c,H,i,s,u,v,w,t,m,g⟩
  exact ⟨_,_,_,_,_,_,_,_,_,(e.mem _ _).mpr u,(e.mem _ _).mpr v,(e.mem _ _).mpr w,
    (e.mem _ _).mpr t,(oldProbe e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr m,(oldGridMatch e _ _ _ _).mpr g⟩

end IU13B2.Dyadic.InternalTree.Loom
