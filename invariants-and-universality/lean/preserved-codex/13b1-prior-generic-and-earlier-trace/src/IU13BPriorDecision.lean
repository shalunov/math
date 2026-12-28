import IU13BPriorNative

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
variable (nat₀ : Native M d A W f K j₀ β)
  (g : Generic Ω G) (vd : Verdict M g a) (cp : Captured M g A f d)

include w₀ nat₀ cp shape in
theorem decide_entry (same : Agrees M g A W β i) (mp : V.mem q M.carrier)
    (ma : V.mem q A) (wi : V.mem i W) (u₀ : V.atPair q i u) {b' : Prop}
    (vote₀ : Vote M g i u b') :
    let e := checkInclusion M g
    (extension M g).atPair (g.name β) (e.j i) (e.j u) ↔ b' := by
  intro e
  let N := extension M g
  obtain ⟨id,ia,ua⟩ := (shape q mp ma).location _ _ u₀
  obtain ⟨F,ini⟩ := initial N (filterObj M g) (e.j i)
  obtain ⟨I,t',y⟩ := native_entry w₀ nat₀ g wi ua
  have k := earlier w₀.main.collapse.maps.1 same ini t'
  obtain ⟨B⟩ := stock_exists N
  obtain ⟨legal,test⟩ := vote₀ F ini
  have eq := cp i ia id F I ini k q u mp u₀ ua B (legal B)
  refine y.trans (Iff.trans ?_ test)
  rw [slot_value ini,slot_value ini,eq]

include w₀ nat₀ cp shape vd in
theorem advances (l : ∀ i, V.mem i m → Agrees M g A W β i) :
    Agrees M g A W β m := by
  intro q mp ma early₀
  have test (i u) (r : V.atPair q i u) (wi : V.mem i W) {b' : Prop} (v' : Vote M g i u b') :=
    decide_entry w₀ shape nat₀ g cp (l i (early₀ _ ⟨_,r⟩)) mp ma wi r v'
  obtain ⟨yes,no⟩ := vd q mp
  constructor
  · intro row
    by_contra ng
    obtain ⟨i,u,r,k,z⟩ := no ng
    obtain ⟨id,ia,_⟩ := (shape q mp ma).location _ _ r
    have wi := (w₀.spine.coords _).mpr ⟨ia,id,k⟩
    exact (test i u r wi z).mp ((pass_iff (checkInclusion M g)).mp row.2.2 i u wi r)
  intro h
  refine ⟨ma,mp,(pass_iff (checkInclusion M g)).mpr ?_⟩
  intro i u wi r
  exact (test i u r wi (yes h _ _ r)).mpr trivial

end IU13B1.Prior
