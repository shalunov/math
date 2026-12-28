import RelayResidualWorld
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

theorem first_strict (hs : V.sub S V.omegaOne)
    (hc : V.AtMost S V.omega) : ∃ a, V.mem a V.omegaOne ∧ V.sub S a := by
  apply Classical.byContradiction
  intro no
  obtain ⟨R,hR⟩ := V.relate S V.omegaOne (V.env S)
    (fun s => V.mem (s 1) (s 0)) (by int16410)
  change V.Rel S V.omegaOne R (fun x y => V.mem y x) at hR
  have ord := V.laws.omegaOne_spec.1.1
  apply smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1
  apply cover_bound (r := R) ⟨V.omega_card,.inl rfl⟩ hc
  · intro x hx
    obtain ⟨y,hy,xy⟩ := ZFCModel.larger (one_inf V) hx
    apply Classical.byContradiction
    intro none
    refine no ⟨y,hy,?_⟩
    intro z hz
    have nx : ¬V.mem x z := fun e => none ⟨z,hz,(hR.2 _ _ hz hx).mpr e⟩
    rcases ord.2.2 _ _ (hs _ hz) hx with e|e|e
    · exact e.symm ▸ xy
    · exact ord.2.1 _ hy _ xy _ e
    · exact (nx e).elim
  · intro i hi B hB
    apply ZFCModel.trans _ (below_one (hs _ hi))
    apply sub_bound
    intro x hx
    obtain ⟨u,v⟩ := (hB _).mp hx
    exact (hR.2 _ _ hi u).mp v

end IU13B2.Dyadic.InternalTree.Loom
