import IU13BPrefixValue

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
variable {φ₀ ψ₀ : Formula} {u₁ v₂ : V.obj}


variable (s' : Cross.Stage V P' L' T' D' Q' R' V.empty)
    (g : Generic (internalOrder s'.it.orderOn) G)
    (A' : Stock (s'.world g)) (mt : Mounted s' X₁ Y₁ U₁ H₁)
    (ct : Cut V P' k J) (hk : V.mem k V.omegaTwo) (nk : V.mem V.empty k)

include mt in
theorem start_active [Countable V.obj] (z : Generic (tripleOrder A₀) Z)
    (st : Starts V Q' R' G Z) (a₁ : Triple A₀ x) :
    (checkInclusion s'.site (s'.before g)).j x ∈ s'.active g A' ↔ x ∈ Z := by
  let e := checkInclusion s'.site (s'.before g)

  constructor
  · rintro ⟨y,⟨u,h⟩,v,l,d'⟩
    have m := (st _ h).mp u v l
    rw [←(root_name s' g).1 v] at d'
    exact z.weaker _ m _ ⟨z.valid _ m,a₁,(step_iff e (z.valid _ m) a₁).mp d'.2.2⟩
  intro hx
  obtain ⟨p₀,v,i,b,e'⟩ := every_slot s' mt x a₁
  have r : p₀ ∈ G := by
    apply (st _ i).mpr
    intro w d'
    obtain rfl := ((s'.it.conditions _).mp ((s'.right _).mp i).1).1.2.1 _ _ _ b d'
    exact e'.symm ▸ hx
  obtain ⟨_,_,_,tab,_,_,_⟩ := mt.evaluated g A'
  have m := s'.active_name g A' tab ⟨r,i⟩ b
  rw [←(root_name s' g).1 v,e'] at m
  exact m

end IU13B1.Causal
