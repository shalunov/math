import RelayConesSplit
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

def basicLaws (l : List Formula) :=
  lawList (gridSlice :: diffCode :: IU11121.Forcing.Syntax.subset 1 0 ::
    IU11121.Forcing.Syntax.subset 0 1 :: joinGraph :: l)

theorem basicLaws.true_in (l : List Formula) : acceptedLaws (basicLaws l) := lawList.true_in _

theorem basicLaws.section (l : List Formula) (h : V.isTrans U)
    (m : V.mem V.omega U) (z : V.mem π U) (d : Grid V π)
    (b : ∀ φ ∈ basicLaws l, Sat V U r₀ φ) :
    FirstTrace.Fragment V U ∧ ∀ θ ∈ l, admitsCut V U θ := by
  unfold basicLaws at b
  obtain ⟨a,k⟩ := lawList.section _ h b
  refine ⟨witnessed_fragment a m (gridSlice.split a m z d (k _ (by simp))) ?_,
    fun _ i => k _ (by simp [i])⟩
  intro θ i x y s w
  apply (cut_sentence h y s θ).mp
  apply clausify_open U _ r₀ _
  · apply b
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    simp only [fragmentList,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with e|e|e|e|e
    · simp [cutSentence,algebraSentence,ex,both] at e
    · exact ⟨diffCode,by simp,congrArg clausify e.symm⟩
    · exact ⟨subset 1 0,by simp,congrArg clausify e.symm⟩
    · exact ⟨subset 0 1,by simp,congrArg clausify e.symm⟩
    exact ⟨joinGraph,by simp,congrArg clausify e.symm⟩
  rintro (_|i)
  · exact y
  exact w i

end IU13B2.Dyadic.InternalTree.Loom
