import RelayLensInside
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


theorem bench_full (t : finiteSlots r₀) (a : r₀ 1 = V.omega) (b : r₀ 2 = V.empty)
    (p : ∀ H, HighEnough V H → V.mem (r₀ 10) H →
      readBench V H V.omega V.empty (r₀ 4) (r₀ 5) (r₀ 6) (r₀ 7)
        (r₀ 8) (r₀ 9) (r₀ 0) (r₀ 10)) :
    benchStatement.holds V.mem r₀ := by
  obtain ⟨D,i⟩ := t.bound
  obtain ⟨H,m,s⟩ := high_enough V D
  have h (j) := s.algebra.trans _ m _ (i j)
  apply (holds_ex V.toSets _ _).mpr
  refine ⟨H,?_⟩
  simp only [holds_both V.toSets]
  refine ⟨holdInputs.on V _ _ _ h,fun _ j _ => s.algebra.trans _ j _,
    fun _ j _ => s.subsets _ j _,?_,?_⟩
  · apply (scope_true V _ 0 (push 2 (fun _ => 3)) _ (basePoint V) ?_).mpr
    · apply (combineLaws.iff V H _ _).mpr
      intro θ n
      exact (List.mem_append.mp n).elim (s.strong _) (s.laws _ _)
    rintro (_|j)
    · exact a
    exact b
  apply (scope_true V _ _ (fun i => benchPick i + 1) _ (r₀ ∘ benchPick) (fun _ => rfl)).mpr
  apply ((ciReadBench 1 2 4 5 6 7 8 9 0 10).choose_spec V _ s.algebra.trans _
    (fun j => h (benchPick j))).mpr
  have u := p _ s (h 10)
  rw [←a,←b] at u
  exact u

end IU13B2.Dyadic.InternalTree.Loom
