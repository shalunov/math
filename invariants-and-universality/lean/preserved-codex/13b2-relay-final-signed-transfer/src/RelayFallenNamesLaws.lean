import RelayFallenNamesCodes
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

theorem ciOldName :
    codesIn (fun V _ r => Labels V (r 3) (r 0) ∧ V.atPair (r 0) (r 2) (r 1)) :=
  ciAnd (ciLabels 3 0) (ciEntry 0 2 1)

noncomputable def labelled :=
  rename (fun _ => 0) (.all (.all (ex (ex ciOldName.choose))))

noncomputable def filteredName :=
  rename (fun _ => 0) (.all (ex (ex (ciRowsForFilter 2 1 0).choose)))

noncomputable def labelLaws := [labelled,filteredName]

theorem labelLaws.true_in : acceptedLaws labelLaws := by
  intro V s θ h
  have c : finiteSlots (s ∘ (fun _ : Nat => 0)) := ⟨[s 0],fun _ => List.mem_cons_self⟩
  simp only [labelLaws,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · apply (renamed _ _ _ _).mpr
    intro P x
    obtain ⟨u,T,l,m⟩ := labels_total V P x
    apply (holds_ex _ _ _).mpr
    refine ⟨u,(holds_ex _ _ _).mpr ⟨T,?_⟩⟩
    exact (finiteSlots.full ciOldName ((((c.prepend P).prepend x).prepend u).prepend T)).mpr ⟨l,m⟩
  apply (renamed _ _ _ _).mpr
  intro P
  obtain ⟨N,T,v⟩ := genericRows.make V P
  apply (holds_ex _ _ _).mpr
  refine ⟨N,(holds_ex _ _ _).mpr ⟨T,?_⟩⟩
  exact (finiteSlots.full (ciRowsForFilter 2 1 0) (((c.prepend P).prepend N).prepend T)).mpr v

end IU13B2.Dyadic.InternalTree.Loom
