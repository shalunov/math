import IU13BPriorEarlier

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


variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (shape : ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x)
variable {j₀ : V.obj}

structure Native (M : Presentation Ω) (d A W f K j₀ β : V.obj) : Prop where
  space : V.Product d A K
  indexMap : V.Map j₀ W W
  acts : ∀ i, V.mem i W → i = V.app j₀ i
  chart : Named M M.carrier W f j₀ d K β

theorem native (M : Presentation Ω) (o : V.Ordinal d) (A W f : V.obj) :
    ∃ K j₀ β, Native M d A W f K j₀ β := by
  obtain ⟨K,m⟩ := V.cartesian d A
  obtain ⟨l,h⟩ := V.relate W W (V.env W) (fun b' => b' 0 = b' 1) (by int16410)
  obtain ⟨j₀,r,k⟩ := select h (fun _ a => ⟨_,a,rfl⟩)
  obtain ⟨β,c⟩ := name_chart M o m M.carrier W f j₀
  exact ⟨_,_,_,m,r,k,c⟩

variable (nat₀ : Native M d A W f K j₀ β)
include w₀ nat₀ in
theorem native_entry (g : Generic Ω G) (wi : V.mem i W) (h : V.mem u A) :
    let E := extension M g
    let e := checkInclusion M g
    ∃ I, InducedBelow M g M.carrier A W f β i I ∧
      (E.atPair (g.name β) (e.j i) (e.j u) ↔
        Causal.Slot E (filterObj M g) E.omega (e.j i) I (e.j (V.app f u))) := by
  intro E e
  obtain ⟨I,l,w⟩ := past (B₀ := M) w₀ g i β
  have d := ((w₀.spine.coords _).mp wi).2.1
  have q := (e.graph _ _ _).mpr ((product_entry nat₀.space _ _).mpr ⟨d,h⟩)
  have r := nat₀.indexMap
  have m := w₀.main.collapse.maps.1
  refine ⟨_,w,((nat₀.chart g).eqn ((e.mem _ _).mpr d) q).trans ?_⟩
  have k := read_slot (F := filterObj M g) (o := E.omega) (StemCode.lift_map e r)
    (StemCode.lift_map e m) ((e.mem _ _).mpr wi) ((e.mem _ _).mpr h) l
  rw [StemCode.lift_app e r wi,StemCode.lift_app e m h,←nat₀.acts _ wi] at k
  exact k

end IU13B1.Prior
