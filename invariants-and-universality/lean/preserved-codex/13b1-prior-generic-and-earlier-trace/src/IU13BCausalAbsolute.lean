import IU13BCausalLater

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

variable {E₁ : ZFCModel.{0}} (e : Inclusion V E₁)

theorem early_iff : early E₁ (e.j p) (e.j i) ↔ early V p i := by
  constructor
  · rintro h x ⟨v,r⟩
    exact (e.mem _ _).mp (h _ ⟨_,(e.graph _ _ _).mpr r⟩)
  rintro h x ⟨v,r⟩
  obtain ⟨y,w,k,rfl,rfl⟩ := Large.Emb.Eval.old_edge e r
  exact (e.mem _ _).mpr (h _ ⟨_,k⟩)

theorem pass_iff {B' : E₁.obj} :
    Pass E₁ (e.j W) B' (e.j p) ↔
      ∀ i v, V.mem i W → V.atPair p i v → E₁.atPair B' (e.j i) (e.j v) := by
  constructor
  · exact fun h _ _ l r => h _ _ ((e.mem _ _).mpr l) ((e.graph _ _ _).mpr r)
  intro h i v l r
  obtain ⟨y,w,k,rfl,rfl⟩ := Large.Emb.Eval.old_edge e r
  exact h _ _ ((e.mem _ _).mp l) k

theorem comparison_iff {A' : Stock V} (a : PairOK A' s H) (b : PairOK A' t K) :
    Compare E₁ E₁.omega (C E₁) (e.j p) (e.j s) (e.j H) (e.j t) (e.j K) ↔
      Compare V V.omega (C V) p s H t K := by
  refine ⟨?_,compare_up e a b⟩
  intro h
  refine ⟨(transferSub e _ _).mp h.1,(transferSub e _ _).mp h.2.1,?_⟩
  intro x m
  obtain ⟨y,n,z,u⟩ := h.2.2 _ ((e.mem _ _).mpr m)
  obtain ⟨_,_,r,l,rfl⟩ := Large.Emb.Eval.old_edge e z
  obtain rfl := e.inj _ _ l
  exact ⟨_,(FirstTrace.lift_real e _).mp n,r,(Cross.tests_iff e a b).mp u⟩

theorem step_iff {A' : Stock V} (a : Triple A' x) (b : Triple A' y) :
    StepBelow E₁ E₁.omega (C E₁) (e.j x) (e.j y) ↔ StepBelow V V.omega (C V) x y := by
  obtain ⟨p,s,H,_,q,_,rfl⟩ := split_triple A' a
  obtain ⟨p',t,K,_,r,_,rfl⟩ := split_triple A' b
  simp only [e.ordered,IU13B2.Dyadic.step_iff]
  exact and_congr (transferSub e _ _) (comparison_iff e q r)

end IU13B1.Causal
