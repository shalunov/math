import RelayHeightTail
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

theorem nestedRows.verdicts (h : nestedRows V A g) (L K : V.obj) :
    ∃ F, ∀ n, V.mem n F ↔ V.mem n V.omega ∧ onTail V g (fun x => Lit V V.omega L K x n) := by
  obtain ⟨F,d⟩ := V.cut V.omega (push V.omega (push g (push L (V.env K))))
    (fun s => ∃ i a, V.mem i (s 1) ∧ V.atPair (s 2) i a ∧
      ∀ x, V.mem x a → Lit V (s 1) (s 3) (s 4) x (s 0))
    (by unfold Lit Settled Downward Dark; int16410)
  refine ⟨F,?_⟩
  intro n
  refine (d n).trans (and_congr_right fun _ => ⟨?_,?_⟩)
  · rintro ⟨i,_,p,q,r⟩
    exact ⟨i,p,by rwa [map_at h.maps q]⟩
  rintro ⟨i,p,q⟩
  exact ⟨i,_,p,(h.maps.2 _ p).2,q⟩

theorem nestedRows.read (h : nestedRows V A g) (c : Circuit V V.omega L R f)
    (d : ∀ n, V.mem n V.omega → decidedAt V V.omega L K n (V.app g (V.succ n)))
    (m : V.mem t (C V)) (e : ∀ n, V.mem n V.omega → (V.mem n t ↔ onTail V g (fun x => V.mem n x)))
    (i₀ : V.mem i V.omega) (a : ∀ x, V.mem x A → Lit V V.omega L K x i) :
    Lit V V.omega L K t i := by
  obtain ⟨F,w⟩ := h.verdicts L K
  refine ⟨V.omega,F,⟨⟨refl _,fun _ _ _ k _ => k⟩,?_⟩,i₀,(w _).mpr ⟨i₀,h.all a⟩⟩
  intro n v
  rw [w,and_iff_right v]
  constructor
  · intro l
    constructor
    · rintro ⟨j,b,p⟩
      obtain ⟨x,y,z⟩ := h.meet l ((e _ ((V.laws.power_spec _ _).mp m _ b)).mp b)
      exact ((lit_dark c v K x).mp y).1 ⟨j,z,p⟩
    rintro ⟨j,b,p,r⟩
    obtain ⟨x,y,z⟩ := h.meet l ((w _).mp r).2
    exact ((lit_dark c v K x).mp y).2 ⟨j,b,p,z⟩
  intro b
  have u := V.laws.infinity.1.2 _ v
  rcases d _ v with l|⟨j,k,p,r⟩|⟨j,k,p,r⟩
  · exact ⟨_,u,l⟩
  · exact (b.1 ⟨j,(e _ k).mpr ⟨_,u,r⟩,p⟩).elim
  exact (b.2 ⟨j,k,p,(w _).mpr ⟨k,_,u,r⟩⟩).elim

end IU13B2.Dyadic.InternalTree.Loom
