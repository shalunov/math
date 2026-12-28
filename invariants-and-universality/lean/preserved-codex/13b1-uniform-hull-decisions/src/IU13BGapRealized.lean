import IU13BGapLongEntries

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


def Realized (ordr : OrderOn V P L) (W q f : V.obj) :=
  V.mem q P ∧ Sheets V P W q f ∧
    (∀ y, V.mem y P → (V.atPair L y q ↔ ∀ i, V.mem i W → V.atPair L y (V.app f i))) ∧
    ∀ {G}, Generic (internalOrder ordr) G →
      (q ∈ G ↔ ∀ i, V.mem i W → V.app f i ∈ G)

theorem realize (ordr : OrderOn V P L) (pro : Projections V P L)
    (h : ByEntries ordr) (sub : V.sub W V.omegaTwo)
    (mq : V.mem q P) (f' : Sheets V P W q f)
    (cover : ∀ x, support V q x → ∃ i, V.mem i W ∧ V.mem x i) :
    Realized ordr W q f := by
  have le (i) (wi : V.mem i W) :=
    (pro.restrict _ (sub i wi) _ _ mq (f'.2 i wi)).2.1
  refine ⟨mq,f',?_,?_⟩
  · intro y my
    refine ⟨fun v i wi => ordr.transitive _ _ _ my mq (f'.1.2 _ wi).1 v (le _ wi),?_⟩
    intro all
    apply h.1 _ _ my mq
    intro x w t
    obtain ⟨i,wi,v⟩ := cover x ⟨w,t⟩
    exact ⟨_,(f'.1.2 _ wi).1,all _ wi,(restrict_pair (f'.2 _ wi) _ _).mpr ⟨t,v⟩⟩
  intro G g
  refine ⟨fun v i wi => g.weaker _ v _ ⟨mq,(f'.1.2 _ wi).1,le _ wi⟩,?_⟩
  intro all
  apply h.2 g _ mq
  intro x m y py
  obtain ⟨i,wi,xi⟩ := cover x m
  have o := ord_mem V.laws.omegaTwo_spec.1.1 (sub _ wi)
  have lt := V.laws.omegaTwo_spec.1.1.1 _ (sub _ wi) _ xi
  have l : V.sub (V.succ x) i :=
    fun _ m => ((V.mem_succ _ _).mp m).elim (o.1 _ xi _) (fun e => e.symm ▸ xi)
  obtain ⟨p,r,_⟩ := pro.restrict _ (next_coord lt) _ _ (f'.1.2 _ wi).1
    ((Bank13B2.shorten (f'.2 _ wi) l).mpr py)
  exact g.weaker _ (all _ wi) _ ⟨(f'.1.2 _ wi).1,p,r⟩

end IU13B1.Gap
