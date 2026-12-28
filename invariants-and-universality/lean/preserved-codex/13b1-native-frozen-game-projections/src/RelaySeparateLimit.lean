import RelaySeparateDecode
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

def locks (V : ZFCModel.{0}) (t g : V.obj) :=
  ∀ n, V.mem n V.omega → ∀ x, V.mem x (V.app g (V.succ n)) → (V.mem n t ↔ V.mem n x)

theorem nestedRows.locks (h : nestedRows V A g)
    (e : ∀ n, V.mem n V.omega → ∀ x y, V.mem x (V.app g (V.succ n)) →
      V.mem y (V.app g (V.succ n)) → (V.mem n x ↔ V.mem n y)) :
    ∃ t, V.mem t (C V) ∧ Loom.locks V t g := by
  obtain ⟨t,m,w⟩ := h.limit
  refine ⟨_,m,?_⟩
  intro n a x b
  have u := V.laws.infinity.1.2 _ a
  rw [w _ a]
  constructor
  · intro q
    have p : onTail V g (fun y => V.mem y (V.app g (V.succ n))) := ⟨_,u,fun _ p => p⟩
    obtain ⟨_,r,s⟩ := h.meet q p
    exact (e _ a _ _ s b).mp r
  exact fun r => ⟨_,u,fun _ s => (e _ a _ _ b s).mp r⟩

theorem locked_same (s : SigmaC V S) (a : nestedRows V (C V) f) (b : nestedRows V (C V) g)
    (p : V.mem t (C V)) (q : V.mem u (C V)) (l : locks V t f) (r : locks V u g)
    (w : ∀ n, V.mem n V.omega → tangled V S (V.app f n) (V.app g n)) : t = u := by
  apply V.laws.ext
  intro n
  by_cases i : V.mem n V.omega
  · have j := V.laws.infinity.1.2 _ i
    obtain ⟨B,k,d⟩ := bit_event V n
    have x := (V.laws.power_spec _ _).mp (a.maps.2 _ j).1
    have y := (V.laws.power_spec _ _).mp (b.maps.2 _ j).1
    have h := w _ j
    constructor
    · exact fun m => Classical.byContradiction fun z => h ⟨B,k.2 _ s,fun _ e => (d _ (x _ e)).mpr ((l _ i _ e).mp m),
        fun _ e c => z ((r _ i _ e).mpr ((d _ (y _ e)).mp c))⟩
    exact fun m => Classical.byContradiction fun z => (h.swap s x) ⟨B,k.2 _ s,fun _ e => (d _ (y _ e)).mpr ((r _ i _ e).mp m),
      fun _ e c => z ((l _ i _ e).mpr ((d _ (x _ e)).mp c))⟩
  exact iff_of_false (fun m => i ((V.laws.power_spec _ _).mp p _ m))
    (fun m => i ((V.laws.power_spec _ _).mp q _ m))

theorem nestedRows.matches (h : nestedRows V A g) (l : Loom.locks V t g) (m : V.mem k V.omega)
    (b : V.mem x (V.app g k)) : MatchesWord V t x k := by
  intro n j
  have i := V.omega_ord.1 _ m _ j
  have a := V.laws.infinity.1.2 _ i
  apply l _ i
  rcases V.omega_ord.2.2 _ _ a m with e|e|e
  · rwa [e]
  · exact h.shrink m e _ b
  exact (not_self (InternalTree.join m j _ e)).elim

end IU13B2.Dyadic.InternalTree.Loom
