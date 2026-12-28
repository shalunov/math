import IU13BPriorChoose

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


structure DeskSet (M : Presentation Ω) (X Y v l b : V.obj) : Prop where
  dataRows : ∃ R, Table M X Y R v ∧
    V.Map l X (V.power M.carrier) ∧
    (∀ i, V.mem i X → DecidesAt V M.carrier M.edges Y R i (V.app l i)) ∧
    Supplies V M.carrier M.edges X Y R b

theorem prepare_desk (M : Presentation Ω) (X Y v : V.obj) :
    ∃ l b, DeskSet M X Y v l b := by
  obtain ⟨R,k'⟩ := table M X Y v
  obtain ⟨l,m,y⟩ := dense_list V M.carrier M.edges X Y R
  obtain ⟨b,h⟩ := supply_table V M.carrier M.edges X Y R
  exact ⟨l,b,⟨_,k',m,y,h⟩⟩

theorem DeskSet.produce (a : DeskSet M X Y v l b) (g : Generic Ω G)
    (d' : Collapse V H A U f (Causal.missed :: l₀)) (h : V.isTrans H)
    (ml : V.mem l A) (mb : V.mem b A) (hit : Reading.Hits V M.carrier M.edges A G)
    (ix : V.mem i X) (ia : V.mem i A) (ty : V.mem t Y)
    (r : Listed (extension M g) (g.name v) ((checkInclusion M g).j i) ((checkInclusion M g).j t)) :
    ∃ y, V.mem y A ∧ V.mem y Y ∧
      Listed (extension M g) (g.name v) ((checkInclusion M g).j i) ((checkInclusion M g).j y) := by
  obtain ⟨R,u,m,k,D,s',w'⟩ := a.dataRows
  have l' := Causal.lookup d' h (List.Mem.head _) m ml ia ix
  obtain ⟨p,y,z',j'⟩ := hit _ l' ((k i ix).dense M)
  have k₀ := (k i ix).received M g ty ((u g _ _ ix ty).mp r) y j'
  obtain ⟨e,q,z,rfl,c,o⟩ := w' _ _ ix ((M.valid _).mpr (g.valid _ y)) k₀
  have p₁ := Causal.lookup d' h (List.Mem.head _) s' mb (d'.hull.pairs _ _ ia z') e
  have p₂ := (s'.2 _ e).1
  exact ⟨_,p₁,p₂,(u g _ _ ix p₂).mpr ⟨_,g.weaker _ y _ ((M.edge _ _).mp c),o⟩⟩

end IU13B1.Prior
