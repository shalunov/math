import IU13BPrefixTest

namespace IU13B1.Causal
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {V' : ZFCModel.{0}} (e : Inclusion V V')
variable {x₁ y₂ c₁ z₂ E₂ : V'.obj}


theorem unpack_step (h : StepBelow V V.omega (C V) x y) :
    ∃ p q s H t K, x = V.ordered p (V.ordered s H) ∧
      y = V.ordered q (V.ordered t K) ∧ V.sub q p ∧ Compare V V.omega (C V) p s H t K := by
  obtain ⟨p,q,a,b,_,rfl,rfl,d,rfl,r,s,t,H,u,K,h,m,n,k⟩ := h
  obtain ⟨rfl,rfl⟩ := ordered_inj h
  exact ⟨_,_,_,_,_,_,congrArg (V.ordered p) m,congrArg (V.ordered q) n,d,k⟩

theorem raw_step :
    StepBelow V' V'.omega (C V') (e.j x) (e.j y) ↔ StepBelow V V.omega (C V) x y := by
  constructor
  · intro h
    obtain ⟨p,q,s,H,t,K,l,r,m,b⟩ := unpack_step h
    obtain ⟨_,a,rfl,rfl,k⟩ := old_pair e l
    obtain ⟨_,_,rfl,rfl,rfl⟩ := old_pair e k
    obtain ⟨_,c,rfl,rfl,j⟩ := old_pair e r
    obtain ⟨_,_,rfl,rfl,rfl⟩ := old_pair e j
    exact (IU13B2.Dyadic.step_iff _ _ _ _ _ _ _).mpr
      ⟨(transferSub e _ _).mp m,(compare_raw e).mp b⟩
  intro h
  obtain ⟨p,q,s,H,t,K,rfl,rfl,m,b⟩ := unpack_step h
  simp only [e.ordered,IU13B2.Dyadic.step_iff]
  exact ⟨(transferSub e _ _).mpr m,(compare_raw e).mpr b⟩

theorem raw_tests :
    Tests V' V'.omega (e.j X) (e.j H) (e.j u) (e.j v) ↔ Tests V V.omega X H u v := by
  rw [tests_iff,tests_iff,←interpret_lift e,←interpret_lift e]
  exact raw_step e

end IU13B1.Causal
