import IU13BGapLifts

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


def RetractAt (V : ZFCModel.{0}) (P L i : V.obj) :=
  ∀ p q, V.mem p P → Bank13B2.Prefix V p i q →
    V.mem q P ∧ V.atPair L p q ∧
    (∀ z, V.mem z P → early V z i → V.atPair L p z → V.atPair L q z) ∧
    (∀ z, V.mem z P → early V z i → V.atPair L z q →
      ∃ y, V.mem y P ∧ V.atPair L y p ∧ Bank13B2.Prefix V y i z)

theorem at_cut (it : Iteration V P L T D) (o : V.Ordinal d)
    (cut : Cut V P d J) (l : V.sub i d) (u : V.mem i V.omegaTwo) :
    RetractAt V J L i := by
  intro p q b pr
  obtain ⟨p₀,e⟩ := (cut _).mp b
  obtain ⟨m,v,r,_⟩ := it.projections.restrict _ u _ _ p₀ pr
  refine ⟨(cut _).mpr ⟨m,early_mono l (prefix_early pr)⟩,v,
    fun z j => r z ((cut _).mp j).1,?_⟩
  intro z j h n
  obtain ⟨y,y₀,yp,yz,_⟩ := local_replace it (ord_mem V.laws.omegaTwo_spec.1.1 u)
    p₀ pr ((cut _).mp j).1 h n
  obtain ⟨w,f⟩ := prefix_exists V y d
  exact ⟨_,(cut _).mpr ⟨prefix_condition it y₀ o f,prefix_early f⟩,
    (it.order _ _ (prefix_condition it y₀ o f) p₀).mpr
      (both_prefixes o f (earlier_prefix it p₀ e) ((it.order _ _ y₀ p₀).mp yp)),
    (Bank13B2.shorten f l).mpr yz⟩

theorem projects (w : RetractAt V P L i) (l : Cut V P i Q)
    (mp : V.mem p P) (r : Bank13B2.Prefix V p i q) (mz : V.mem z Q) (a : V.atPair L z q) :
    ∃ y, V.mem y P ∧ V.atPair L y p ∧ V.atPair L y z := by
  obtain ⟨y,b,h,j⟩ := (w _ _ mp r).2.2.2 _ ((l _).mp mz).1 ((l _).mp mz).2 a
  exact ⟨_,b,h,(w _ _ b j).2.1⟩

end IU13B1.Gap
