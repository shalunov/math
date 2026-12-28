import IU13BPriorFault

namespace IU13B1.Prior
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

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {yes : Bool} {p' h' x' y' : V.obj}

variable {N₁ : ZFCModel.{0}}
variable (z : Generic Ω Z) (g : Generic Ω' G)
variable (l : Inclusion (extension M z) N₁) (e : Inclusion (extension B₀ g) N₁)
variable (co : ∀ x, e.j ((checkInclusion B₀ g).j x) = (compose (checkInclusion M z) l).j x)

include co in
theorem equal_past (fit : Fit M B₀ g A W β i Z)
    (full : Rows M z M.carrier A W ξ = Reading.Trace V A Z)
    {I₁ : (extension M z).obj} {I₂ : (extension B₀ g).obj}
    (u : InducedBelow M z M.carrier A W f ξ i I₁)
    (t : InducedBelow B₀ g M.carrier A W f β i I₂) :
    l.j I₁ = e.j I₂ := by
  apply N₁.laws.ext
  intro y
  rw [l.members,e.members]
  constructor
  · rintro ⟨x,m,rfl⟩
    obtain ⟨p,v,h,rfl⟩ := (u _).mp m
    rw [full] at v
    have a := (M.valid _).mpr (z.valid _ v.2)
    exact ⟨_,(t _).mpr ⟨p,(fit p a v.1 h).mpr v.2,h,rfl⟩,co _⟩
  rintro ⟨x,m,rfl⟩
  obtain ⟨p,v,h,rfl⟩ := (t _).mp m
  have b : p ∈ Rows M z M.carrier A W ξ := by
    rw [full]
    exact ⟨v.1,(fit _ v.2.1 v.1 h).mp v⟩
  exact ⟨_,(u _).mpr ⟨p,b,h,rfl⟩,(co _).symm⟩

include w₀ tr in
theorem on_short (wi : V.mem i W) (h : V.mem u A) :
    let E := extension B₀ g
    let e := checkInclusion B₀ g
    ∃ I, InducedBelow B₀ g M.carrier A W f β i I ∧
      (E.atPair (g.name β) (e.j i) (e.j u) ↔
        Causal.Slot E (filterObj B₀ g) E.omega (e.j (V.app j i)) I (e.j (V.app f u))) := by
  intro E e
  obtain ⟨I,l,w⟩ := past (B₀ := B₀) w₀ g i β
  have d' := ((w₀.spine.coords _).mp wi).2.1
  have q := (e.graph _ _ _).mpr ((product_entry tr.space _ _).mpr ⟨d',h⟩)
  have r := w₀.spine.onto.1
  have m := w₀.main.collapse.maps.1
  refine ⟨_,w,((tr.votes g).eqn ((e.mem _ _).mpr d') q).trans ?_⟩
  have k := read_slot (F := filterObj B₀ g) (o := E.omega) (StemCode.lift_map e r)
    (StemCode.lift_map e m) ((e.mem _ _).mpr wi) ((e.mem _ _).mpr h) l
  rw [StemCode.lift_app e r wi,StemCode.lift_app e m h] at k
  exact k

end IU13B1.Prior
