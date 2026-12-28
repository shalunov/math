import IU13BGapAlign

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


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (trn : Translation (Cross.graph ordr) (Cross.graph other) d A U f b π v W j K β μ R S D T σ)

    (sh : ∀ x, V.mem x (Cross.graph ordr).carrier → V.mem x A → Hulls.Packet V A d x)
    (next : ClosedNext V A) (lim : NoLast V d) (top : V.mem d V.omegaTwo)
    (proj : Projections V P L)

variable {α γ δ ι : V.obj}
def Coherent (ordr : OrderOn V P L) (other : OrderOn V P' L')
    (A W f j d K A₁ t f₁ ι α q : V.obj) (Z Y : Set V.obj) :=
  ∀ i, V.mem i W → ∃ k, V.mem k W ∧ V.sub i k ∧
    JoinedAt ordr other A W f j d K A₁ t f₁ ι α q k Z Y

include src trn top in
theorem cofinal [Countable V.obj] (bk : ReadBack (Cross.graph ordr) (Cross.graph other).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (col : Collapse V H₁ A₁ U₁ f₁ l₁) (z' : Generic (internalOrder ordr) Z)
    (pr : Projections V P' L') (mp : V.mem q P')
    (runs : Coherent ordr other A W f j d K A₁ t f₁ ι α q Z G₀) :
    Visits (Cross.graph ordr) other A W β j t q A₁ Z
      (Rows (Cross.graph ordr) z' (Cross.graph other).carrier A₁ t γ) := by
  have sp := src.spine
  have od := ord_mem V.laws.omegaTwo_spec.1.1 top
  have ot := ord_mem V.laws.omegaOne_spec.1.1 sp.short
  have sub (i k) (iw : V.mem i W) (kw : V.mem k W) (ik : V.sub i k) :
      V.sub (V.app j i) (V.app j k) := by
    intro l lm
    obtain ⟨x,xw,rfl⟩ := sp.onto.2 _ (ot.1 _ (sp.onto.1.2 _ iw).1 _ lm)
    exact (sp.order _ _ xw kw).mpr (ik _ ((sp.order _ _ xw iw).mp lm))
  intro l lt
  obtain ⟨i,iw,rfl⟩ := sp.onto.2 _ lt
  obtain ⟨a',aw,ia,aa⟩ := runs _ iw
  obtain ⟨G,g,m,_,s₀⟩ := align ordr other src trn top bk col z' pr mp aw aa
  refine ⟨G,g,m,?_⟩
  intro x xg e k kw
  have comb : ∃ s, V.mem s W ∧ V.sub i s ∧ V.sub k s := by
    have kd := ((sp.coords _).mp kw).2.1
    have id := ((sp.coords _).mp iw).2.1
    rcases od.2.2 _ _ id kd with rfl|r|r
    · exact ⟨_,iw,fun _ m => m,fun _ m => m⟩
    · exact ⟨_,kw,(ord_mem od kd).1 _ r,fun _ m => m⟩
    exact ⟨_,iw,fun _ m => m,(ord_mem od id).1 _ r⟩
  obtain ⟨u,uw,iu,ku⟩ := comb
  obtain ⟨b',bw,ub,ab⟩ := runs _ uw
  obtain ⟨Y,y,r,fit,s₁⟩ := align ordr other src trn top bk col z' pr mp bw ab
  have ib : V.sub i b' := fun _ v => ub _ (iu _ v)
  have kb : V.sub k b' := fun _ v => ub _ (ku _ v)
  have xp := g.valid _ xg
  have m₀ := (s₀ _ xp (early_mono (sub _ _ iw aw ia) e)).1.mpr xg
  have m₁ := (s₁ _ xp (early_mono (sub _ _ iw bw ib) e)).1.mp m₀
  exact ⟨Y,y,r,m₁,fun _ v m' e' => (s₁ _ m' (early_mono (sub _ _ kw bw kb) e')).2 v,
    fun _ mp' pa ep => fit _ mp' pa (early_mono kb ep)⟩

end IU13B1.Gap
