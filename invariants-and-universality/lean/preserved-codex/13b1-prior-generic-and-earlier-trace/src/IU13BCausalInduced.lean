import IU13BCausalAtStage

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

def InducedBelow (N : Presentation Ω') (g : Generic Ω' G)
    (P A W f β i : V.obj) (I : (extension N g).obj) :=
  ∀ z, (extension N g).mem z I ↔ ∃ q ∈ Rows N g P A W β, early V q i ∧
    (checkInclusion N g).j (V.app f q) = z

theorem induced_below (N : Presentation Ω') (g : Generic Ω' G)
    {I : (extension N g).obj} (m : V.Map f A U)
    (h : History (extension N g) ((checkInclusion N g).j P) ((checkInclusion N g).j W)
      ((checkInclusion N g).j f) (g.name β) ((checkInclusion N g).j i) I) :
    InducedBelow N g P A W f β i I := by
  let e := checkInclusion N g
  intro z
  rw [h]
  constructor
  · rintro ⟨q,l,w,r,t⟩
    obtain ⟨p,y,rfl⟩ := (e.members _ _).mp l
    obtain ⟨u,v,m₀,a₀,rfl⟩ := Large.Emb.Eval.old_edge e w
    obtain rfl := e.inj _ _ a₀
    exact ⟨_,⟨pair_at m m₀,y,t⟩,(early_iff e).mp r,congrArg e.j (map_at m m₀)⟩
  rintro ⟨q,⟨a,y,b⟩,r,rfl⟩
  exact ⟨_,(e.mem _ _).mpr y,(e.graph _ _ _).mpr (m.2 _ a).2,(early_iff e).mpr r,b⟩

include w₀ in
theorem past (g : Generic Ω' G) (i β : V.obj) :
    let E := extension B₀ g
    let e := checkInclusion B₀ g
    ∃ I, History E (e.j M.carrier) (e.j W) (e.j f) (g.name β) (e.j i) I ∧
      InducedBelow B₀ g M.carrier A W f β i I := by
  intro E e
  obtain ⟨I,r⟩ := history (StemCode.lift_map e w₀.main.collapse.maps.1)
    (e.j M.carrier) (e.j W) (g.name β) (e.j i)
  exact ⟨I,r,induced_below B₀ g w₀.main.collapse.maps.1 r⟩

end IU13B1.Causal
