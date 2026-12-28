import RelayInternalNumbers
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

def allNumbers (V : ZFCModel.{0}) (π r H : V.obj) :=
  numberTable V π r H ∧ ∀ n, V.mem n V.omega → ∃ i, V.mem i V.omega ∧ Bit V π H n i

theorem Diagram.correct (b : Diagram V π Y d r) (h : numberTable V π r H)
    (a : ∀ n m, V.mem n V.omega → V.mem m n → V.mem m Y ∨ ∃ i, V.mem i V.omega ∧ Bit V π H m i) :
    ∀ n, V.mem n V.omega → ∀ i, V.mem i V.omega → (Bit V π H n i ↔ V.app d i = n) := by
  obtain ⟨T,v⟩ := V.cut V.omega (push π (push H (push d (V.env V.omega))))
    (fun s => ¬ ∀ i, V.mem i (s 4) → (Bit V (s 1) (s 2) (s 0) i ↔ V.atPair (s 3) i (s 0)))
      (by unfold Bit Address; int16410)
  change ∀ n, V.mem n T ↔ V.mem n V.omega ∧ ¬ ∀ i, V.mem i V.omega →
    (Bit V π H n i ↔ V.atPair d i n) at v
  have trivialEq (n i) (k : V.mem i V.omega) : V.atPair d i n ↔ V.app d i = n :=
    ⟨map_at b.list,fun e => e ▸ (b.list.2 _ k).2⟩
  intro n j i k
  by_contra p
  have t := (v _).mpr ⟨j,fun y => p ((y _ k).trans (trivialEq _ _ k))⟩
  obtain ⟨m,w,x⟩ := V.laws.foundation T (fun e => V.laws.empty_spec _ (e ▸ t))
  obtain ⟨l,q⟩ := (v _).mp w
  have prev (u) (z : V.mem u m) (i) (f : V.mem i V.omega) :
      Bit V π H u i ↔ V.app d i = u := by
    have g : ∀ i, V.mem i V.omega → (Bit V π H u i ↔ V.atPair d i u) :=
      Classical.byContradiction fun d₀ => x u z ((v _).mpr ⟨V.omega_ord.1 _ l _ z,d₀⟩)
    exact (g _ f).trans (trivialEq _ _ f)
  apply q
  intro y u
  rw [trivialEq m y u,h.2 _ _ l u]
  constructor
  · intro c
    apply V.laws.ext
    intro z
    constructor
    · intro d₀
      obtain ⟨t,g,rfl⟩ := b.onto _ (b.transitive _ (b.list.2 _ u).1 _ d₀)
      obtain ⟨v,k₀,e⟩ := (c _ g).mp ((b.bit _ _ g u).mpr d₀)
      rwa [(prev _ k₀ _ g).mp e]
    intro s
    have mem : V.mem z Y := by
      rcases a _ _ l s with e|⟨t,g,k₀⟩
      · exact e
      rw [←(prev _ s _ g).mp k₀]
      exact (b.list.2 _ g).1
    obtain ⟨t,g,rfl⟩ := b.onto _ mem
    exact (b.bit _ _ g u).mp ((c _ g).mpr ⟨_,s,(prev _ s _ g).mpr rfl⟩)
  intro e z f
  rw [b.bit _ _ f u,e]
  refine ⟨fun d₀ => ⟨_,d₀,(prev _ d₀ _ f).mpr rfl⟩,?_⟩
  rintro ⟨_,d₀,y₀⟩
  rwa [(prev _ d₀ _ f).mp y₀]

end IU13B2.Dyadic.InternalTree.Loom
