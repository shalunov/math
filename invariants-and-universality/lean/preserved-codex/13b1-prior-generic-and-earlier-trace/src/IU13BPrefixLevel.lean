import IU13BPrefixInside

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


theorem BeforeCut.lift (b' : BeforeCut V W j c k) :
    BeforeCut V' (e.j W) (e.j j) (e.j c) (e.j k) := by
  intro x y u t h
  obtain ⟨_,_,a,rfl,rfl⟩ := Large.Emb.Eval.old_edge e h
  exact (e.mem _ _).mpr (b' _ _ ((e.mem _ _).mp u) ((e.mem _ _).mp t) a)

theorem below_position (sp : Spine V A a d W t j) (m : V.mem i W) :
    BeforeCut V W j i (V.app j i) := by
  intro x y u r h
  rw [←map_at sp.onto.1 h]
  exact (sp.order _ _ u m).mpr r

theorem all_positions (sp : Spine V A a d W t j) (s : V.sub t k) :
    BeforeCut V W j d k := fun _ _ _ _ p => s _ (pair_domain sp.onto.1 p).2

theorem join_cut {G' : Set V.obj} (g : Generic Ω' G) (z : Generic Ω₁ G')
    (ct : Cut V P k M₁.carrier) (valid : ∀ x ∈ G, V.mem x P) (seg : segment V G M₁.carrier = G')
    (o : V.Ordinal d) (oc : V.Ordinal c) (ok : V.Ordinal k) (sub : V.sub c d)
    (j₀ : BeforeCut V W j c k) (m : V.Map f A U)
    (r : Named B₀ E W f j d K β) (l : Named M₁ E W f j d K ξ) :
    let e₀ := checkInclusion B₀ g
    let e₁ := checkInclusion M₁ z
    ∃ ι : Inclusion (extension M₁ z) (extension B₀ g),
      (∀ x, ι.j (e₁.j x) = e₀.j x) ∧
      Same (extension B₀ g) (ι.j (z.name ξ)) (g.name β) (e₀.j c) := by
  intro e₀ e₁
  obtain ⟨ι,b',filter,_⟩ := align (B₀ := M₁) B₀ g ct valid z seg
  have q := Chart.lift ι (l z) (StemCode.lift_map e₁ m)
  change Chart _ _ _ (ι.j (e₁.j E)) (ι.j (e₁.j W)) (ι.j (e₁.j f))
    (ι.j (e₁.j j)) (ι.j (e₁.j d)) (ι.j (e₁.j K)) _ at q
  change ∀ x, ι.j (e₁.j x) = e₀.j x at b'
  simp only [b'] at q
  exact ⟨ι,b',chart_before filter (ordinal_up e₀ ok) (ordinal_up e₀ o) (j₀.lift e₀)
    (ordinal_up e₀ oc).1 ((transferSub e₀ _ _).mpr sub) q (r g)⟩

end IU13B1.Causal
