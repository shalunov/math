import IU13BGapScheduledTrace

namespace IU13B1.PairedCuts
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

open IU13B1.Gap


def Entries (M : Presentation Ω) (η : V.obj) :=
  ∀ {G}, ∀ g : Generic Ω G, ∀ i u,
    let e := checkInclusion M g
    (extension M g).atPair (g.name η) (e.j i) (e.j u) ↔
      Occurs V G (V.ordered i u)

theorem entries (M : Presentation Ω) : ∃ η, Entries M η := by
  let C := V.sUnion M.carrier
  obtain ⟨R,t⟩ := V.relate C M.carrier (V.env V.empty)
    (fun s => V.mem (s 0) (s 1)) (by int16410)
  change V.Rel C M.carrier R V.mem at t
  obtain ⟨η,r⟩ := Sparse.represents M C R
  refine ⟨η,?_⟩
  intro G g i u e
  have h := see (e := e) (I₀ := g.name η) (r g) (V.ordered i u)
  rw [e.ordered] at h
  refine h.trans ?_
  constructor
  · rintro ⟨m,p,y,w⟩
    exact ⟨p,y,(t.2 _ _ m ((M.valid _).mpr (g.valid _ y))).mp w⟩
  rintro ⟨p,y,w⟩
  have mp := (M.valid _).mpr (g.valid _ y)
  have a : V.mem (V.ordered i u) C := (V.laws.union_spec _ _).mpr ⟨p,mp,w⟩
  exact ⟨a,p,y,(t.2 _ _ a mp).mpr w⟩

end IU13B1.PairedCuts
