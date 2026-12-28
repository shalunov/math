import IU13BPrefixIndependent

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
variable {M₂ : V.obj} {O₁ : V.obj}


def Desk (N : Presentation Ω) (g : Generic Ω G) (E W f j d K i : V.obj)
    (I : (extension N g).obj) :=
  let e := checkInclusion N g
  let B := extension N g
  ∃ X, Chart B (filterObj N g) B.omega (e.j E) (e.j W) (e.j f) (e.j j) (e.j d) (e.j K) X ∧
    History B (e.j E) (e.j W) (e.j f) X (e.j i) I

theorem desk (N : Presentation Ω) (g : Generic Ω G) (o : V.Ordinal d)
    (m : V.Map f A U) (E W j K i : V.obj) : ∃ I, Desk N g E W f j d K i I := by
  let e := checkInclusion N g
  obtain ⟨X,h⟩ := chart (ordinal_up e o) (filterObj N g) (extension N g).omega
    (e.j E) (e.j W) (e.j f) (e.j j) (e.j K)
  obtain ⟨I,q⟩ := history (StemCode.lift_map e m) (e.j E) (e.j W) X (e.j i)
  exact ⟨I,X,h,q⟩

include w₀ in
theorem desk_transfer (g : Generic Ω' G) (z : Generic Ω₁ Z)
    (ι : Inclusion (extension M₁ z) (extension B₀ g))
    (b' : ∀ x, ι.j ((checkInclusion M₁ z).j x) = (checkInclusion B₀ g).j x)
    (h : Initial (extension B₀ g) (filterObj B₀ g) ((checkInclusion B₀ g).j (V.app j i))
      (ι.j (filterObj M₁ z))) (o : V.Ordinal d) (l : V.mem i W) (r : Named B₀ M.carrier W f j d K β)
    {I : (extension M₁ z).obj} (d' : Desk M₁ z M.carrier W f j d K i I) :
    let e := checkInclusion B₀ g
    History (extension B₀ g) (e.j M.carrier) (e.j W) (e.j f) (g.name β) (e.j i) (ι.j I) := by
  intro e
  obtain ⟨C,q,u'⟩ := d'
  have y := Chart.lift ι q (StemCode.lift_map (checkInclusion M₁ z) w₀.main.collapse.maps.1)
  have a' := history_up ι u'
  simp only [b'] at y a'
  have b := ((w₀.spine.coords _).mp l).2.1
  have t' := ord_mem V.laws.omegaOne_spec.1.1 w₀.spine.short
  have k' := ord_mem t' (w₀.spine.onto.1.2 _ l).1
  have st := chart_before h (ordinal_up e k') (ordinal_up e o) ((below_position w₀.spine l).lift e)
    (ordinal_up e (ord_mem o b)).1 ((transferSub e _ _).mpr (o.1 _ b)) y (r g)
  exact (history_same st).mp a'

end IU13B1.Causal
