import RelayPressRestricted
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

theorem join_commutes (e : Inclusion V E) (j : JoinBits V π x y t)
    (k : V.mem t (C V)) {u : E.obj}
    (l : JoinBits E (e.j π) (e.j x) (e.j y) u) (m : E.mem u (C E)) : e.j t = u := by
  have o : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  apply E.laws.ext
  intro n
  by_cases a : E.mem n E.omega
  · obtain ⟨n,_,rfl⟩ := (digit e _).mp a
    rw [e.mem,j,l,←e.zero,←o]
    simp only [oldSome1,old_address]
  exact iff_of_false (fun b => a ((E.laws.power_spec _ _).mp ((lift_real e _).mpr k) _ b))
    (fun b => a ((E.laws.power_spec _ _).mp m _ b))

theorem oldPaired (e : Inclusion V E) (d : Grid V π) (a : Circuit V V.omega L R f)
    (m : V.mem i V.omega) (x y K : V.obj) :
    pairedTest E E.omega (e.j L) (e.j K) (e.j π) (e.j i) (e.j x) (e.j y) ↔
    pairedTest V V.omega L K π i x y := by
  constructor
  · rintro ⟨u,w,b,p⟩
    obtain ⟨t,r,j⟩ := join_bits d x y
    rw [← join_commutes e j r b w,← e.natural] at p
    exact ⟨_,r,j,(lit_absolute a e m K t).mp p⟩
  rintro ⟨t,r,j,p⟩
  obtain ⟨u,w,b⟩ := join_bits (grid_up d e) (e.j x) (e.j y)
  refine ⟨_,w,b,?_⟩
  rw [← join_commutes e j r b w,← e.natural]
  exact (lit_absolute a e m K t).mpr p

theorem oldPairReal (e : Inclusion V E) (d : Grid V π) (z x y : V.obj) :
    pairReal E (e.j π) (e.j z) (e.j x) (e.j y) ↔ pairReal V π z x y := by
  constructor
  · rintro ⟨L,K,i,h,j⟩
    obtain ⟨L,K,i,rfl,rfl,rfl,b⟩ := graph_down e d h
    obtain ⟨l,_,_,c⟩ := saved_iff.mp b
    exact ⟨_,_,_,b,(oldPaired e d c l.2.2.1 _ _ _).mp j⟩
  rintro ⟨L,K,i,w,u⟩
  obtain ⟨l,_,_,c⟩ := saved_iff.mp w
  have y₀ := c.up e
  rw [e.natural] at y₀
  exact ⟨_,_,_,saved_iff.mpr ⟨deck_up d l e,_,_,y₀⟩,(oldPaired e d c l.2.2.1 _ _ _).mpr u⟩

end IU13B2.Dyadic.InternalTree.Loom
