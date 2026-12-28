import IU13BPairPrompt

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


theorem window_of_prompt [Countable V.obj] (ordr : OrderOn V P L)
    (pro : Projections V P L) (ii : V.mem i V.omegaTwo)
    (master : Reading.Master V P L A p)
    (earlier : ∀ Q, Cut V P i Q → ∀ X, V.mem X A → DenseOn V Q L X →
      ∃ k, Prompt V P L A p X k) :
    Window ordr A p i := by
  intro Q ct q r
  have mr := pro.restrict _ ii _ _ master.1 r
  have mq := (ct _).mpr ⟨mr.1,prefix_early r⟩
  have hit {G} (g : Generic (internalOrder ordr) G) (pg : p ∈ G) :
      Reading.Hits V Q L A (segment V G Q) := by
    intro X xa d
    obtain ⟨_,h⟩ := earlier Q ct X xa d
    obtain ⟨y,yg,x,u,mp,_,yx,ux,ua,ok⟩ := find_early ordr h g pg
    obtain ⟨z,zg,zy,zp⟩ := g.directed _ yg _ pg
    have zx := ordr.transitive _ _ _ (g.valid _ zg) (g.valid _ yg) mp zy.2.2 yx
    have mu := d.1 _ ux
    exact ⟨u,⟨g.weaker _ zg _ ⟨g.valid _ zg,((ct _).mp mu).1,ok _ (g.valid _ zg) zp.2.2 zx⟩,mu⟩,ua,ux⟩
  refine ⟨⟨mq,?_⟩,?_,?_⟩
  · intro X xa d x xq xle
    obtain ⟨Z,z,xz⟩ := IU11121.Forcing.generate (internalOrder (cut_order ordr ct)) (p := x) xq
    obtain ⟨G,g,k,u⟩ := enlarge ordr pro ii ct z master.1 r (z.weaker _ xz _ ⟨xq,mq,xle⟩)
    obtain ⟨l,lg,la,lx⟩ := hit g u X xa d
    rw [k] at lg
    obtain ⟨b,m,n,t⟩ := z.directed _ xz _ lg
    exact ⟨l,la,lx,b,z.valid _ m,n.2.2,t.2.2⟩
  · intro G g pg
    exact ⟨cut_generic ordr pro ii ct g,⟨g.weaker _ pg _ ⟨master.1,mr.1,mr.2.1⟩,mq⟩,hit g pg⟩
  intro Z z qz
  obtain ⟨G,g,l,u⟩ := enlarge ordr pro ii ct z master.1 r qz
  exact ⟨l ▸ hit g u,_,g,l,u,visited _ master g u⟩

end IU13B1.PairedCuts
