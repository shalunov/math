import IU13BPrefixBound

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
variable {N : V.obj} {α γ Λ : V.obj} {φ₀ ψ₀ : Formula}


theorem pool_child [Countable V.obj] (M : Presentation Ω) (d₀ : Describes Condition φ₀)
    (ord : V.Ordinal a) (st : RankStage V a H)
    (pool : Pool V φ₀ M.carrier M.edges V.omega V.empty H N)
    (raw : Belongs V M.edges p n N) (hp : Ω.valid p)
    (ok : ∀ {G}, ∀ g : Generic Ω G, p ∈ G → g.mem (g.name ν) (g.name N)) :
    ∃ w, V.atPair N w p ∧ ∀ {G}, ∀ g : Generic Ω G, p ∈ G → g.name w = g.name ν := by
  obtain ⟨_,⟨_,l,i⟩,_⟩ := raw
  obtain ⟨y,m,s,h₀⟩ := (pool.2 _).mp i
  obtain ⟨G,g,_⟩ := IU11121.Forcing.generate Ω hp
  obtain ⟨A'⟩ := stock_exists (extension M g)
  obtain ⟨Z'⟩ := triple_presentation A'
  obtain ⟨_,_,z⟩ := large_pool M g ord st m A' Z' (value_single M g d₀ s A' Z')
  have sy := s
  obtain ⟨_,_,_,_,r⟩ := s
  obtain ⟨K,sm,c⟩ := cone_set M z r m h₀ ((M.edge _ _).mp l)
  obtain ⟨w,j,v⟩ := cone_code M z m sm c ν
  have hit {G} (g : Generic Ω G) (u : p ∈ G) : g.mem (g.name ν) (g.name y) := by
    obtain ⟨B⟩ := stock_exists (extension M g)
    obtain ⟨L⟩ := triple_presentation B
    have q := pooled M g pool L.carrier
      (fun _ _ _ a b c => value_single M g d₀ ⟨_,_,a,b,c⟩ B L)
    rw [value_single M g d₀ sy B L,←q]
    exact ok g u
  obtain ⟨_,b,y',i'⟩ := graft M z d₀ sy m j sm c hp (by
    intro G g hp'
    rw [v g hp' (hit g hp')]
    exact hit g hp')
  exact ⟨w,(pool.2 _).mpr ⟨_,b,y',i'⟩,fun g u => v g u (hit g u)⟩

def Guard (V : ZFCModel.{0}) (I v n N x : V.obj) :=
  ∃ y, y = interpret V I v ∧ ((V.mem y N ∧ V.mem x y) ∨ (¬V.mem y N ∧ V.mem x n))

theorem guardF : Uniform (fun V r => Guard V (r 1) (r 2) (r 3) (r 4) (r 0)) := by
  unfold Guard
  apply exF
  apply con
  · apply valueF
  packetFO

end IU13B1.Causal
