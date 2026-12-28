import IU13BPrefixRaw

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


theorem out_iff {i x y : V'.obj} :
    Out V' V'.omega (C V') (e.j s) i x y ↔
      Out V' V'.omega (e.j (C V)) (e.j s) i x y := by
  refine ⟨fun q => (old_tags_any e q).2,?_⟩
  rintro ⟨hy,k,hk,u,hu,r,l⟩
  exact ⟨old_space e _ hy,_,hk,_,old_space e _ hu,r,l⟩

theorem tests_raw :
    IU13B2.Dyadic.Tests V' V'.omega (C V') (e.j s) (e.j t) (e.j x) (e.j y) ↔
    IU13B2.Dyadic.Tests V V.omega (C V) s t x y := by
  rw [←tests_absolute e V.omega (C V),e.natural]
  have act (i) : Active V' V'.omega (C V') (e.j t) i (e.j x) ↔
      Active V' V'.omega (e.j (C V)) (e.j t) i (e.j x) := by
    constructor
    · rintro ⟨v,_,r⟩
      exact ⟨_,old_tags_any e r⟩
    rintro ⟨v,h,r⟩
    exact ⟨_,old_space e _ h,(out_iff e).mpr r⟩
  constructor
  · intro r i hi a v h o
    exact r _ hi (mt (act _).mp a) _ (old_space e _ h) ((out_iff e).mpr o)
  intro r i hi a v _ o
  have b := old_tags_any e o
  exact r _ hi (mt (act _).mpr a) _ b.1 b.2

theorem compare_raw :
    Compare V' V'.omega (C V') (e.j p) (e.j s) (e.j H) (e.j t) (e.j K) ↔
      Compare V V.omega (C V) p s H t K := by
  unfold Compare
  rw [transferSub,transferSub]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · intro h x m
    obtain ⟨y,n,z,u⟩ := h _ ((e.mem _ _).mpr m)
    obtain ⟨_,_,r,l,rfl⟩ := Large.Emb.Eval.old_edge e z
    obtain rfl := e.inj _ _ l
    exact ⟨_,(FirstTrace.lift_real e _).mp n,r,(tests_raw e).mp u⟩
  intro h x m
  obtain ⟨v,w,rfl⟩ := (e.members _ _).mp m
  obtain ⟨y,n,z,u⟩ := h _ w
  exact ⟨_,(FirstTrace.lift_real e _).mpr n,(e.graph _ _ _).mpr z,(tests_raw e).mpr u⟩

end IU13B1.Causal
