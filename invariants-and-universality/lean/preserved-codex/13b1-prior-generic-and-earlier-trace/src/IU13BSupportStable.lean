import IU13BSupportHull

namespace IU13B1.Supports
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


/-- The trace in an intermediate segment still supplies every decision
of the master on the larger order. -/
structure Stable (M : Presentation Ω) (A b π τ s r v : V.obj)
    (G : Set V.obj) (J : V.obj) : Prop where
  hits : Hits V M.carrier M.edges A G
  test : Accept V π s r (Stream V b G)
  full : ∃ F, Generic Ω F ∧ segment V F J = G
  every : ∀ {F}, ∀ g : Generic Ω F, segment V F J = G →
    Reading.Trace V A F = Reading.Trace V A G ∧ Stream V b F = Stream V b G ∧
      ∀ i, V.mem i V.omega →
        (g.mem (check M g i) (g.name τ) ↔ Scan V π v (Stream V b G) i)

theorem stable [Countable V.obj] (it : Iteration V P L T D)
    (hi : V.mem a V.omegaOne) (c : Cut V P a J) (w : Cut V P V.omegaOne S)
    (N : Presentation (internalOrder (cut_order it.orderOn w)))
    (m : Reading.Master V S L A q) (read : Reading.Reader N A b π τ s r v)
    (h : ∀ p, V.mem p S → V.mem p A → early V p a)
    (g : Generic (internalOrder (cut_order it.orderOn c)) G) (hq : q ∈ G) :
    Stable N A b π τ s r v G J := by
  have l := V.laws.omegaTwo_spec
  have sub := (ord_mem l.1.1 l.2.1).1 _ hi
  obtain ⟨I,u,rfl⟩ := enlarge_filter it (l.1.1.1 _ l.2.1 _ hi) c g
  have z := segment_generic it l.2.1 w u
  have eq := segment_twice (G := I) c w sub
  have every {F} (f : Generic (internalOrder (cut_order it.orderOn w)) F)
      (e : segment V F J = segment V I J) (x) (m : V.mem x A) :
      x ∈ F ↔ x ∈ segment V I J := by
    rw [←e]
    exact ⟨fun a => ⟨a,(c _).mpr ⟨((w _).mp (f.valid _ a)).1,
      h x (f.valid _ a) m⟩⟩,fun a => a.1⟩
  have hit := master_hits N ((master_graph _ N).mpr m) z
    (show q ∈ segment V I S from ⟨hq.1,cut_inside c w sub q hq.2⟩)
  have hits : Hits V N.carrier N.edges A (segment V I J) := by
    intro E i d
    obtain ⟨x,hx,x₀,x₁⟩ := hit _ i d
    exact ⟨x,(every z eq _ x₀).mp hx,x₀,x₁⟩
  have test := (read.test _).mpr hits
  refine ⟨hits,test,⟨_,z,eq⟩,?_⟩
  intro F f e
  have u' : Stream V b F = Stream V b (segment V I J) := by
    ext i
    exact and_congr_right fun j => every f e _ (read.domain.2 _ j).1
  refine ⟨Set.ext fun x => and_congr_right (every f e x),u',?_⟩
  rw [←u']
  exact read.digit f (u'.symm ▸ test)

end IU13B1.Supports
