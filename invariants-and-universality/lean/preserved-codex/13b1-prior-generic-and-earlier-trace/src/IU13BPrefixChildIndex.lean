import IU13BPrefixMap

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
variable {φ₀ ψ₀ : Formula} {u₁ v₂ : V.obj}


def SourceChild (V : ZFCModel.{0}) (v i u : V.obj) :=
  ∃ x z y p, i = V.ordered x z ∧ u = V.ordered y p ∧ V.atPair x y p ∧ V.atPair v y z

def Listing (V : ZFCModel.{0}) (T F v b : V.obj) :=
  ∃ D B, V.Map b D B ∧ V.Product T F B ∧
    ∀ x z, V.mem x T → V.mem z (V.app v x) →
      V.atPair b (V.ordered x z) (V.app b (V.ordered x z)) ∧
      SourceChild V v (V.ordered x z) (V.app b (V.ordered x z))

theorem listing (e : Read.Evaluation V T F R v) : ∃ b, Listing V T F v b := by
  obtain ⟨X,a⟩ := V.cartesian T (V.sUnion R)
  obtain ⟨B,k⟩ := V.cartesian T F
  obtain ⟨D,u⟩ := V.cut X (V.env v)
    (fun s => ∃ x z t, s 0 = V.ordered x z ∧ V.atPair (s 1) x t ∧ V.mem z t)
    (by int16410)
  change ∀ i, V.mem i D ↔ V.mem i X ∧ ∃ x z t, i = V.ordered x z ∧ V.atPair v x t ∧ V.mem z t at u
  obtain ⟨U,l⟩ := V.relate D B (V.env v) (fun s => SourceChild V (s 2) (s 0) (s 1))
    (by unfold SourceChild; int16410)
  change V.Rel D B U (SourceChild V v) at l
  obtain ⟨b,m,h⟩ := select l (by
    intro i hi
    obtain ⟨j,x,z,t,rfl,xt,tz⟩ := (u _).mp hi
    have ix := ((product_entry a _ _).mp j).1
    obtain rfl := map_at e.map xt
    obtain ⟨y,⟨p,hp,yp⟩,rfl⟩ := (e.rule _ ix _).mp tz
    have iy := Read.stays e.trans ix ⟨_,hp,yp⟩
    exact ⟨_,(product_entry k _ _).mpr ⟨iy,hp⟩,_,_,_,_,rfl,rfl,yp,(e.map.2 _ iy).2⟩)
  refine ⟨b,D,B,m,k,?_⟩
  intro x z hx hz
  have a' := (e.map.2 _ hx)
  have ix := (u _).mpr ⟨(product_entry a x z).mpr
    ⟨hx,(V.laws.union_spec _ _).mpr ⟨_,a'.1,hz⟩⟩,_,_,_,rfl,a'.2,hz⟩
  exact ⟨(m.2 _ ix).2,h _ ix⟩

end IU13B1.Causal
