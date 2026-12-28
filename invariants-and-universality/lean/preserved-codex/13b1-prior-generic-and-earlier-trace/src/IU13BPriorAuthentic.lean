import IU13BPriorPrepared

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

def Faithful (M : Presentation Ω) (A W f d K j₀ β b π v τ c : V.obj) :=
  Native M d A W f K j₀ β ∧
  ∀ {G}, ∀ g : Generic Ω G, c ∈ G →
    Reading.Hits V M.carrier M.edges A G ∧ Captured M g A f d ∧
    Rows M g M.carrier A W β = Reading.Trace V A G ∧
    ∀ n, V.mem n V.omega → (g.mem (check M g n) (g.name τ) ↔
      Scan V π v (Stream V b (Rows M g M.carrier A W β)) n)

variable (src : Source M a d p τ H A U f b π s r v X Y Z₀ W t j (Causal.missed :: l₀))

include src shape in
theorem authentic (o : V.Ordinal d) (acc : Access M d p l u) (ml : V.mem l A) (mu : V.mem u A)
    (le : Refines Ω c p) (q : Reading.Master V M.carrier M.edges A c)
    (vd : ∀ {G}, ∀ g : Generic Ω G, Verdict M g a) :
    ∃ K j₀ β, Faithful M A W f d K j₀ β b π v τ c := by
  obtain ⟨K,j₀,β,n⟩ := native M o A W f
  refine ⟨K,j₀,β,n,?_⟩
  intro G g cg
  have hit := master_hits M q g cg
  obtain ⟨_,_,k⟩ := src.high
  have cp := acc.capture g src.main.collapse k.transitive ml mu hit (g.weaker _ cg _ le)
  have eq := whole src shape n g (vd g) cp o
  refine ⟨hit,cp,eq,?_⟩
  intro x m
  rw [eq,stream_sub src.main.read.domain]
  exact src.main.read.digit g ((src.main.read.test _).mpr hit) x m

theorem faithful_digits (z : Generic Ω Z) (zc : c ∈ Z)
    (f' : Faithful M A W f d K j₀ β b π v τ c) (g : Generic Ω' G)
    (tr : Translation M B₀ d A U f b π v W j K₁ ξ μ R S D T σ)
    (eq : Rows B₀ g M.carrier A W ξ = Rows M z M.carrier A W β)
    (source : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀) :
    ∀ n, V.mem n V.omega →
      (g.mem (check B₀ g n) (g.name σ) ↔ z.mem (check M z n) (z.name τ)) := by
  intro n m
  rw [(digits source tr g).2 _ m,(f'.2 z zc).2.2.2 _ m,eq]

end IU13B1.Prior
