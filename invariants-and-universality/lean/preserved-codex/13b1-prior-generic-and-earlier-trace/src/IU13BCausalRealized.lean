import IU13BCausalOrigin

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

theorem realize [Countable V.obj]
    (cmp : ComparedAt M B₀ p q h C' f₀ Q' R' k d A U f b π v W j l l₁) :
    ∃ K β μ R S D T σ ν x y q' f' u' A₁ U₁ f₁ I,
      Translation M B₀ d A U f b π v W j K β μ R S D T σ ∧
      Refines Ω' q' q ∧ real V x ∧ real V y ∧
      Evaluator B₀ h V.empty (V.succ V.one) V.empty u' ∧
      V.isTrans U₁ ∧ Count V U₁ ∧
      ∃ Z, ∃ z : Generic Ω Z, p ∈ Z ∧
        (extension M z).atPair (z.name f₀) (check M z x) (check M z y) ∧
      ∃ G, ∃ g : Generic Ω' G, q' ∈ G ∧
        CandidateAt B₀ A₁ U₁ f₁ q' l I g ∧
        Inner V A S f₁ (Collected V A₁ f₁ G) = Rows B₀ g M.carrier A W β ∧
        (∀ n, V.mem n V.omega → (g.mem (check B₀ g n) (g.name σ) ↔
          Bank13B2.read V (Collected V A₁ f₁ G) (V.app f₁ T) n)) ∧
        (∀ a b, real V a → real V b →
          ((extension M z).atPair (z.name f₀) (check M z a) (check M z b) ↔
            (extension B₀ g).atPair (g.name f') (check B₀ g a) (check B₀ g b))) ∧
        Admits B₀ g h ν ∧ (Admits B₀ g h σ → g.name ν = g.name σ) ∧
        ¬((extension B₀ g).atPair (g.name u') (g.name ν) (check B₀ g x) ↔ V.atPair C' x y) := by
  obtain ⟨_,_,_,_,_,_,_,_,ν,x,y,_,f',_,tr₀,ok,le,_,ev,neg,
    _,_,_,_,_,_,_,_,_,_,_,_,nx,_,_,_,_,_,_,_,I,_,zp,run⟩ := cmp
  obtain ⟨Z,z,hz⟩ := IU11121.Forcing.generate Ω zp.1
  obtain ⟨hg,G,g,_,qg,can,row,read,eq,n⟩ := run z hz
  have c := nx.data.collapse
  exact ⟨_,_,_,_,_,_,_,_,ν,x,y,_,f',_,_,_,_,I,tr₀,le,neg.left,neg.right,ev,c.transitive,
    c.count,Z,z,z.weaker _ hz _ zp,hg,G,g,qg,can,row,read,eq,(ok g).1,(ok g).2,n⟩

end IU13B1.Causal
