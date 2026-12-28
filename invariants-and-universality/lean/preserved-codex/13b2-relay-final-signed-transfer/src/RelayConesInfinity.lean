import RelayConesRealPair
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

def inductiveCode (i z : Nat) : Formula :=
  both (.mem z i) (.all (.imp (.mem 0 (i+1)) (ex (both (.mem 0 (i+2))
    (.all (iffF (.mem 0 1) (either (.mem 0 2) (.eq 0 2))))))))

def omegaCode : Formula :=
  both (.all (.imp (.mem 0 2) .bot)) (both (inductiveCode 0 1)
    (.all (.imp (inductiveCode 0 2) (subset 1 0))))

theorem inductiveCode.full (V : ZFCModel.{0}) (s : Nat → V.obj) (i z : Nat)
    (k : s z = V.empty) :
    (inductiveCode i z).holds V.mem s ↔ V.inductiveSet (s i) := by
  rw [inductiveCode,holds_both V.toSets]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨k ▸ (show V.mem (s z) (s i) from a),?_⟩
    intro x m
    obtain ⟨y,d⟩ := (holds_ex V.toSets _ _).mp (b x m)
    obtain ⟨n,l⟩ := (holds_both V.toSets _ _ _).mp d
    have e : y = V.succ x := by
      apply V.laws.ext
      intro u
      have q := (holds_iff V.toSets _ _ _).mp (l u)
      rw [holds_either V.toSets] at q
      exact q.trans (successor_iff V.laws x u).symm
    exact e ▸ (show V.mem y (s i) from n)
  intro a
  refine ⟨show V.mem (s z) (s i) from k.symm ▸ a.1,?_⟩
  intro x m
  apply (holds_ex V.toSets _ _).mpr
  refine ⟨V.succ x,(holds_both V.toSets _ _ _).mpr ⟨a.2 _ m,?_⟩⟩
  intro u
  rw [holds_iff V.toSets,holds_either V.toSets]
  exact successor_iff V.laws x u

theorem omegaCode.full (V : ZFCModel.{0}) (s : Nat → V.obj)
    (h : omegaCode.holds V.mem s) : s 0 = V.omega ∧ s 1 = V.empty := by
  obtain ⟨a,b⟩ := (holds_both V.toSets _ _ _).mp h
  have e : s 1 = V.empty := V.laws.ext _ _ fun x =>
    ⟨fun i => (a x i).elim,fun i => (V.laws.empty_spec _ i).elim⟩
  obtain ⟨i,j⟩ := (holds_both V.toSets _ _ _).mp b
  have q := V.laws.infinity.2 _ ((inductiveCode.full V s 0 1 e).mp i)
  have p := j V.omega ((inductiveCode.full V (push V.omega s) 0 2 e).mpr V.laws.infinity.1)
  exact ⟨V.laws.ext _ _ (fun x => ⟨p x,q x⟩),e⟩

end IU13B2.Dyadic.InternalTree.Loom
