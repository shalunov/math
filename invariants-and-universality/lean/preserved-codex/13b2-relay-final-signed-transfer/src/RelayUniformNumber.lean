import RelayUniformSigned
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

theorem uniformSection.digits (a : uniformSection V l π z x y β)
    (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V)) (u : V.mem y (C V)) :
    uniformDigits V l π z x y β := by
  obtain ⟨U,Y,P,L,B,q,s,n,t,h,q₀,j⟩ := a
  have ω := t.pair.sub _ t.omega
  obtain ⟨d,r,b⟩ := make_diagram g t.pair.extension n ω
  obtain ⟨D,p,l',F,c,w,k,rfl,rfl,rfl⟩ := t.pair.write g b
  obtain ⟨H,e⟩ := b.all_numbers g ω
  obtain ⟨i,o,f⟩ := b.onto _ ω
  have i₀ := (k.2 _).mpr ⟨o,by rw [f]; exact t.omega⟩
  have q₁ := (t.pair.generic.inside q q₀).1
  obtain ⟨q',n₀,rfl⟩ := b.onto _ (t.pair.sub _ q₁)
  have old (a : Fin 24) : V.mem (s a) U := by
    have z₀ := t.enters a.val
    simpa only [readWindow,dite_eq_left a.isLt] using z₀
  choose s' t₀ z₀ using fun a => b.onto _ (t.pair.sub _ (old a))
  have eq : V.app d ∘ s' = s := funext z₀
  have y₀ (a) := (k.2 _).mpr ⟨t₀ a,by rw [z₀]; exact old a⟩
  have z' := (pairedWindow (l := l) (β := β) w b k t.pair g e i₀ f y₀ m v u).mpr
    (by rw [eq]; exact ⟨t,h⟩)
  refine ⟨_,_,_,_,_,_,_,_,q',_,z'.1,z'.2,(k.2 _).mpr ⟨n₀,q₁⟩,(b.bit _ _ n₀ w.filter).mpr q₀,?_⟩
  apply everyReading.digits b w.column k
  rw [eq,f]
  exact j

theorem uniform_exact (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V))
    (u : V.mem y (C V)) (l : List Formula) (β : Prop) :
    uniformDigits V l π z x y β ↔ uniformSection V l π z x y β :=
  ⟨fun a => a.section g m v u,fun a => a.digits g m v u⟩

end IU13B2.Dyadic.InternalTree.Loom
