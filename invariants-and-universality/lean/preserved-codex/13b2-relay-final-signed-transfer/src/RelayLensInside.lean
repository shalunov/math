import RelayLensQuery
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


theorem bench_inside (t : V.isTrans U) (a : r₀ 1 = V.omega) (b : r₀ 2 = V.empty)
    (n : Sat V U r₀ benchStatement) :
    verifiedSection V U (r₀ 3) V.omega V.empty (r₀ 4) (r₀ 5) (r₀ 6) (r₀ 7)
      (r₀ 8) (r₀ 9) (r₀ 0) (r₀ 10) := by
  obtain ⟨H,m,k⟩ := (inside_ex _ _ _ _).mp n
  simp only [inside_both] at k
  obtain ⟨v,c,p,q,w⟩ := k
  have d : completeInside V U H := fun x j y e z => p _ (t _ m _ j) j y e (fun _ _ => z _)
  have u := holdInputs.off V r₀ U H 10 v
  have ω : V.mem V.omega H := a ▸ u 1 (by decide)
  have tr : V.isTrans H := by
    intro x j y z
    have r := t _ m _ j
    exact c _ r j y (t _ r _ z) z
  refine ⟨H,⟨m,tr,ω,fun x j z => d _ ω x j ((V.laws.power_spec _ _).mp z),?_⟩,d,u 3 (by decide),?_⟩
  · apply (combineLaws.iff V H (basePoint V) _).mp
    apply (scope_by _ 0 (push 2 (fun _ => 3)) (push H r₀) (basePoint V)
      (t _ m) ?_).mp q
    rintro (_|i)
    · exact a
    exact b
  have y := (scope_by _ 0 (fun i => benchPick i+1) (push H r₀) (r₀ ∘ benchPick)
    (t _ m) (fun _ => rfl)).mp w
  rw [←a,←b]
  exact ((ciReadBench 1 2 4 5 6 7 8 9 0 10).choose_spec V _ tr (r₀ ∘ benchPick)
    (fun i => u (benchPick i) (by unfold benchPick; split <;> omega))).mp y

end IU13B2.Dyadic.InternalTree.Loom
