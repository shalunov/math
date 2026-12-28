import RelayPadAtCut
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

def catchesSmall (V : ZFCModel.{0}) (A : V.obj) :=
  V.mem V.omega A → V.sub V.omega A → ∀ X, V.mem X A → Count V X → V.sub X A

theorem needsSmall (V : ZFCModel.{0}) : Needs V (catchesSmall V) := by
  have a := needsFour (V := V)
    (fun X o _ _ f => V.Map f X o ∧ V.InjOn f X) (D.injection V 0 1 2)
  apply (a.both (needWays V)).gives
  rintro A ⟨h,v⟩ z w X i n
  obtain ⟨f,m,j,k⟩ := h X V.omega X X i z i i n
  intro x b
  have c := j.2 _ b
  obtain ⟨x',l,u⟩ := v.2 _ _ m (w _ c.1) ⟨x,c.2⟩
  exact (k x' x (pair_domain j u).1 b (map_at j u)) ▸ l

def followsRules (V : ZFCModel.{0}) (A : V.obj) :=
  V.mem V.omega A → V.sub V.omega A → ∀ H g, V.mem H A → V.mem g A → Rule V H g →
    ∀ x y z, V.mem x A → V.mem y A → V.mem x H → V.mem y H →
      V.mem z H → V.atPair g (V.ordered x y) z → V.mem z A

theorem needsRules (V : ZFCModel.{0}) : Needs V (followsRules V) := by
  have a := needsFour (V := V)
    (fun H g x y W => ∀ z, V.mem z W ↔ V.mem z H ∧
      ∃ t, t = V.ordered x y ∧ V.atPair g t z) (by int16410)
  apply (a.both (needsSmall V)).gives
  rintro A ⟨h,v⟩ n i H g p q u x y z b c b' c' m k
  obtain ⟨W,t⟩ := V.cut H (push g (push x (V.env y))) (fun s =>
    ∃ w, w = V.ordered (s 2) (s 3) ∧ V.atPair (s 1) w (s 0)) (by int16410)
  obtain ⟨D,e,d⟩ := h _ _ _ _ p q b c ⟨W,t⟩
  have l := u _ _ b' c' D (fun r => (d r).trans (and_congr_right fun _ =>
    ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩))
  exact v n i _ e l _ ((d _).mpr ⟨m,_,rfl,k⟩)

end IU13B2.Dyadic.InternalTree.Loom
