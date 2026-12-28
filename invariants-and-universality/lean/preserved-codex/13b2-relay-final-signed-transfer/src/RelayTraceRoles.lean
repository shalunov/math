import RelayTraceLevel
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

theorem reveal_record (M : Presentation O) (M' : Presentation O') (b : Generic O' I)
    (f i : V.obj) : reveals V I (recoverAt M M' f i b) := by
  obtain ⟨T,t⟩ := table_exists V M.carrier M'.carrier M'.edges f i
  rw [←t.hit (M := M) (M' := M') b]
  intro E e B h
  obtain ⟨X,x⟩ := E.cut (e.j M.carrier) (push B (E.env (e.j T)))
    (fun s => ∃ q, E.mem q (s 1) ∧ E.atPair (s 2) (s 0) q) (by int16410)
  refine ⟨X,?_⟩
  intro y
  refine (x y).trans ?_
  constructor
  · rintro ⟨m,q,l,u⟩
    obtain ⟨p,_,rfl⟩ := (e.members _ _).mp m
    obtain ⟨r,k,rfl⟩ := (h _).mp l
    exact ⟨p,⟨r,k,(e.graph _ _ _).mp u⟩,rfl⟩
  rintro ⟨p,⟨r,k,l⟩,rfl⟩
  exact ⟨(e.mem _ _).mpr (t.first_hit l).1,_,(h _).mpr ⟨_,k,rfl⟩,(e.graph _ _ _).mpr l⟩

theorem RoundTrip.roles (h : RoundTrip M M' f g i j) (b : Generic O' I)
    (k : G = recoverAt M M' f i b) :
    ∃ z : Generic O G, I = recoverAt M' M g j z ∧ reveals V G I ∧ reveals V I G := by
  subst G
  obtain ⟨z,t⟩ := h b
  refine ⟨z,t.symm,?_,reveal_record M M' b f i⟩
  have u : reveals V (recoverAt M M' f i b) (recoverAt M' M g j z) := reveal_record M' M z g j
  rwa [t] at u

theorem recover_segment {O₁ O₂ : IU11121.Forcing.Order V.toSets}
    (M : Presentation O) (M' : Presentation O') (b : Generic O' I)
    (N : Presentation O₁) (N' : Presentation O₂)
    (c : Cut V M.carrier x N.carrier) (d : Cut V M'.carrier z N'.carrier)
    (s : Generic O₂ (segment V I N'.carrier))
    (x₀ : V.Ordinal x) (z₀ : V.Ordinal z) (l : V.sub x i) (o : V.Ordinal i)
    (v : ∀ a w, V.mem a x → V.atPair f a w → V.mem w z)
    (k : keepsSlots V I N'.carrier z) :
    segment V (recoverAt M M' f i b) N.carrier = recoverAt N N' f x s := by
  ext p
  constructor
  · rintro ⟨⟨_,u⟩,m⟩
    exact ⟨m,(recorded_segment M' b N' s d z₀ k c x₀ l o v ((c _).mp m).2).mp u⟩
  rintro ⟨m,u⟩
  have a := (c _).mp m
  exact ⟨⟨a.1,(recorded_segment M' b N' s d z₀ k c x₀ l o v a.2).mpr u⟩,m⟩

end IU13B2.Dyadic.InternalTree.Loom
