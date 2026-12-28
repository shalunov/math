import IU13BCausalInduced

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

theorem read_slot (r : V.Map j W t) (m : V.Map f A U)
    (w : V.mem i W) (x : V.mem v A) (h : History V P W f B i I) :
    ReadSlot V F o P W f j B i v ↔ Slot V F o (V.app j i) I (V.app f v) := by
  constructor
  · rintro ⟨_,k,y,u,z,H,l,g⟩
    rw [map_at r u,map_at m z,history_eq h l]
    exact g
  exact fun g => ⟨w,_,_,(r.2 _ w).2,(m.2 _ x).2,_,h,g⟩

include w₀ tr in
theorem entry (g : Generic Ω' G) (wi : V.mem i W) (h : V.mem u A) :
    let E := extension B₀ g
    let e := checkInclusion B₀ g
    ∃ I, InducedBelow B₀ g M.carrier A W f β i I ∧
      (E.atPair (g.name β) (e.j i) (e.j u) ↔
        Slot E (filterObj B₀ g) E.omega (e.j (V.app j i)) I (e.j (V.app f u))) := by
  intro E e
  obtain ⟨I,l,w⟩ := past (B₀ := B₀) w₀ g i β
  have d := ((w₀.spine.coords _).mp wi).2.1
  have q := (e.graph _ _ _).mpr ((product_entry tr.space _ _).mpr ⟨d,h⟩)
  have r := w₀.spine.onto.1
  have m := w₀.main.collapse.maps.1
  refine ⟨_,w,((tr.votes g).eqn ((e.mem _ _).mpr d) q).trans ?_⟩
  rw [←StemCode.lift_app e r wi,←StemCode.lift_app e m h]
  exact read_slot (StemCode.lift_map e r) (StemCode.lift_map e m)
    ((e.mem _ _).mpr wi) ((e.mem _ _).mpr h) l

end IU13B1.Causal
