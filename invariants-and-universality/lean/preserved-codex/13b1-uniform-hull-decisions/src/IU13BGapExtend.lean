import IU13BGapProjections

namespace IU13B1.Gap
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

open IU13B1.Prior


variable (ordr : OrderOn V P L) (pro : Projections V P L)
    (ii : V.mem i V.omegaTwo) (ct : Cut V P i Q)

include pro ii in
theorem enlarge [Countable V.obj] (z : Generic (internalOrder (cut_order ordr ct)) Z)
    (mp : V.mem p P) (pr : Bank13B2.Prefix V p i q) (qz : q ∈ Z) :
    ∃ G, Generic (internalOrder ordr) G ∧ segment V G Q = Z ∧ p ∈ G := by
  let N := Cross.graph (cut_order ordr ct)
  let e := checkInclusion N z
  have := extension_countable N z
  obtain ⟨Y,car⟩ := quotient_set e P Q i (filter_mem N z) (fun _ k => z.valid _ k)
  let o := tail_order e ordr car
  obtain ⟨F,h,m⟩ := generate (internalOrder o) ((car _).mpr ⟨p,⟨mp,q,qz,pr⟩,rfl⟩)
  obtain ⟨G,g,t,rfl⟩ := Tail.reverse ordr pro ii ct z e car h
  exact ⟨G,g,t.symm,(projected_iff e _).mp m⟩

def Window (ordr : OrderOn V P L) (A p i : V.obj) :=
  ∀ Q, ∀ ct : Cut V P i Q, ∀ q, Bank13B2.Prefix V p i q →
    Reading.Master V Q L A q ∧
    (∀ {G}, Generic (internalOrder ordr) G → p ∈ G →
      Generic (internalOrder (cut_order ordr ct)) (segment V G Q) ∧
      q ∈ segment V G Q ∧ Reading.Hits V Q L A (segment V G Q)) ∧
    ∀ {Z}, Generic (internalOrder (cut_order ordr ct)) Z → q ∈ Z →
      Reading.Hits V Q L A Z ∧
        ∃ G, Generic (internalOrder ordr) G ∧ segment V G Q = Z ∧ p ∈ G ∧
          Reading.Hits V P L A G

theorem visited (h : Reading.Master V P L A p) (g : Generic (internalOrder ordr) G)
    (pg : p ∈ G) : Reading.Hits V P L A G := by
  let N := Cross.graph ordr
  have hits := Reading.master_hits N ((master_graph ordr N).mpr h) g pg
  intro D a d
  apply hits D a
  refine ⟨fun _ k => (N.valid _).mpr (d.1 _ k),?_⟩
  intro x j
  have p₀ := (N.valid _).mp j
  obtain ⟨y,t,r⟩ := d.2 _ p₀
  exact ⟨_,t,(N.edge _ _).mpr ⟨d.1 _ t,p₀,r⟩⟩

end IU13B1.Gap
