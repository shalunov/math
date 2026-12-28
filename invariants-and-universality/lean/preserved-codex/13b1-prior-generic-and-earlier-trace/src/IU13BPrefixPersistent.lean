import IU13BPrefixBasal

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


def Persistent (M : Presentation Ω) (sys : System V P' L' T' D' φ ψ)
    (I a d A U f b π v W j t : V.obj) :=
  ∃ J₀, ∃ root : Cut V P' t J₀,
    let N₀ := Cross.graph (cut_order sys.iter.orderOn root)
    ∃ K₀ β₀ μ₀ R₀ S₀ D₀ T₀ σ₀,
      Translation M N₀ d A U f b π v W j K₀ β₀ μ₀ R₀ S₀ D₀ T₀ σ₀ ∧
      ∀ k J, V.sub t k → V.mem k V.omegaTwo → ∀ cut : Cut V P' k J,
        let N := Cross.graph (cut_order sys.iter.orderOn cut)
        ∀ K β μ R S D T σ, Translation M N d A U f b π v W j K β μ R S D T σ →
          ∀ {G}, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn cut)) G,
            Basal M N g I a A f W β ∧
            ∃ z : Generic (internalOrder (cut_order sys.iter.orderOn root)) (segment V G J₀),
              Rows N₀ z M.carrier A W β₀ = Rows N g M.carrier A W β ∧
              ∃ ι : Inclusion (extension N₀ z) (extension N g),
                (∀ x, ι.j ((checkInclusion N₀ z).j x) = (checkInclusion N g).j x) ∧
                  ι.j (z.name σ₀) = g.name σ

include w₀ in
theorem persistent [Countable V.obj] (sys : System V P' L' T' D' φ ψ)
    (pre : ∀ x, V.mem x I ↔ V.mem x M.carrier ∧ early V x a)
    (fix : ∀ {Z}, Generic Ω Z → ∀ x, V.mem x I ↔ x ∈ Z ∧ early V x a)
    (l : V.mem I A) (o : V.Ordinal d)
    (shape : ∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x) :
    Persistent M sys I a d A U f b π v W j t := by
  obtain ⟨J₀,c⟩ := cut_exists V P' t
  let N₀ := Cross.graph (cut_order sys.iter.orderOn c)
  obtain ⟨_,_,_,_,_,_,_,_,copy⟩ := translate w₀ N₀ o
  refine ⟨J₀,c,_,_,_,_,_,_,_,_,copy,?_⟩
  intro k J sub hk cut N K β μ R S D T σ tr₀ G g
  have ht := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ w₀.spine.short
  have z := lower_generic sys.iter ht hk c cut sub g
  have eq : N₀.carrier = J₀ := graph_carrier _
  refine ⟨basal w₀ tr₀ g pre fix l,z,?_⟩
  apply independent w₀ tr₀ g z (show Cut V P' t N₀.carrier from eq.symm ▸ c)
    _ _ o (ord_mem V.laws.omegaTwo_spec.1.1 ht) (fun _ u => u) shape copy
  · exact fun x u => ((cut _).mp (g.valid x u)).1
  rw [eq]

end IU13B1.Causal
