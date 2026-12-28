import IU13BPriorPickup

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


variable (o' : OrderOn V J L) (c' : Cut V J a Q)
    (N' : Presentation (internalOrder (cut_order o' c')))
    (h' : Generic (internalOrder (cut_order o' c')) Z)
    (g' : Generic (internalOrder o') G) (seg : Z = segment V G Q)
    (ck : CheckMap N' J X U) (rep : Report V J Q L U N'.edges X R)

variable (pr : Projections V J L) (ha : V.mem a V.omegaTwo)
    {X₂ Y₂ : (extension N' h').obj}
    (car : Carrier (checkInclusion N' h') J a Z Y₂)
    (ct : LiftedNames N' h' X A X₂) {h : V.obj}
    (ds : Dispatcher (Cross.graph o') X R l b)
    (mgd : Managed V A V.omega S l b U h) (master : Reading.Master V J L A q)

include g' seg ck rep pr ha car ct ds mgd master in
theorem transferred (qg : q ∈ G) :
    let e := checkInclusion N' h'
    let E := extension N' h'
    Reading.Hits E Y₂ (e.j L) X₂ (projected e G) := by
  intro e E D₂ dm dense₂
  obtain ⟨τ,k,r,rfl⟩ := (ct _).mp dm
  obtain ⟨x,xg,xτ⟩ := Tail.dense o' pr ha c' N' h' g' seg car dense₂
  let B := Cross.graph o'
  have y := (reported o' c' N' h' g' seg ck rep k (g'.valid _ xg)).mpr ⟨xg,xτ⟩
  obtain ⟨z,v,az,w⟩ := ds.pick g' mgd (master_hits B (actual_master o' B master) g' qg)
    k r ((B.valid _).mpr (g'.valid _ xg)) y
  have j := (B.valid _).mp v
  obtain ⟨zg,zt⟩ := (reported o' c' N' h' g' seg ck rep k j).mp w
  refine ⟨e.j z,(projected_iff e _).mpr zg,(ct _).mpr ?_,zt⟩
  obtain ⟨zz,d⟩ := ck.graph.2 _ j
  exact ⟨_,zz,mgd.2.2.2.2.2.1 _ _ az d,(check_eq N' h' (ck.label _ _ d)).symm⟩

end IU13B1.Prior
