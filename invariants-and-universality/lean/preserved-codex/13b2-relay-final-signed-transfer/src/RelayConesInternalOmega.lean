import RelayConesInfinity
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

theorem inductiveCode.inside (t : V.isTrans U) (s : Nat → V.obj) (i z : Nat)
    (k : s z = V.empty) (m : V.mem (s i) U) :
    Sat V U s (inductiveCode i z) ↔ V.inductiveSet (s i) := by
  rw [inductiveCode,inside_both]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨k ▸ (show V.mem (s z) (s i) from a),?_⟩
    intro x j
    have w := t _ m _ j
    obtain ⟨y,b',d⟩ := (inside_ex _ _ _ _).mp (b x w j)
    obtain ⟨n,l⟩ := (inside_both _ _ _ _ _).mp d
    have e : y = V.succ x := by
      apply V.laws.ext
      intro u
      by_cases q : V.mem u U
      · have r := (inside_iff _ _ _ _ _).mp (l u q)
        rw [inside_either] at r
        exact r.trans (successor_iff V.laws x u).symm
      exact iff_of_false (fun a => q (t _ b' _ a))
        (fun a => q (((successor_iff V.laws x u).mp a).elim (t _ w _) (fun l => l.symm ▸ w)))
    exact e ▸ (show V.mem y (s i) from n)
  intro a
  refine ⟨show V.mem (s z) (s i) from k.symm ▸ a.1,?_⟩
  intro x _ l
  apply (inside_ex _ _ _ _).mpr
  refine ⟨V.succ x,t _ m _ (a.2 _ l),(inside_both _ _ _ _ _).mpr ⟨a.2 _ l,?_⟩⟩
  intro u _
  rw [inside_iff,inside_either]
  exact successor_iff V.laws x u

theorem omegaCode.inside (t : V.isTrans U) (w : V.mem V.omega U) (s : Nat → V.obj) :
    Sat V U (push V.omega (push V.empty s)) omegaCode := by
  rw [omegaCode,inside_both,inside_both]
  refine ⟨fun _ _ a => V.laws.empty_spec _ a,
    (inductiveCode.inside t _ _ _ rfl w).mpr V.laws.infinity.1,?_⟩
  intro x m d
  have i := (inductiveCode.inside t (push x (push V.omega (push V.empty s))) 0 2 rfl m).mp d
  exact fun _ _ => V.laws.infinity.2 _ i _

end IU13B2.Dyadic.InternalTree.Loom
