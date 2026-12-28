import RelayOffsetAbsolute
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

theorem Offset.cover (d : Offset V a f) (e : Inclusion V E)
    (o : e.j V.omegaOne = E.omegaOne) (t : e.j V.omegaTwo = E.omegaTwo)
    {B : E.obj} (c : Count E B) :
    ∃ S, V.sub S V.omegaTwo ∧ Count V S ∧
      ∀ x, E.mem x E.omegaTwo → E.mem (E.app (e.j f) x) B → E.mem x (e.j S) := by
  obtain ⟨X,l,h⟩ := (d.absolute e t).preimage c
  obtain ⟨S,s,u,w⟩ := support_cover e o t l h.1
  exact ⟨S,s,u,fun x j k => w _ ((h.2 _).mpr ⟨j,k⟩)⟩

theorem support_clock (sys : System V P L T D₀ φ ψ) (hc : CH V)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) G) :
    let K := extension N h
    let u := checkInclusion N h
    ∃ f, Offset V a f ∧ Offset K (u.j a) (u.j f) ∧
      ∀ p, graphCS K p → ∃ S, V.sub S V.omegaTwo ∧ Count V S ∧ ∀ x,
        support K p x → ∃ y, V.mem y S ∧ u.j y = x := by
  intro K u
  obtain ⟨f,d⟩ := offset_map i
  have o := omega_one sys (.inl i) c N h
  have t := omega_two sys hc (.inl i) c N h
  refine ⟨f,d,d.absolute u t,?_⟩
  rintro p ⟨_,_,B,v,b,r⟩
  obtain ⟨S,s,m,q⟩ := support_cover u o t v b
  exact ⟨S,s,m,fun x l => (u.members _ _).mp (q _ (r _ l))⟩

end IU13B2.Dyadic.InternalTree.Loom
