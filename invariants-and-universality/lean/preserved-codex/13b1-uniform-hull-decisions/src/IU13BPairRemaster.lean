import IU13BPairResume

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

variable {g₁ h : V.obj}
variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (ht : V.mem t V.omegaTwo) (lim : NoLast V t)
    (rd : Rise.Ready V P L A)


def Adjustable (ordr : OrderOn V P L) (A q t : V.obj) :=
  Regulated ordr A q t ∧
    ∀ i, V.mem i t → V.mem i A → ∀ b, Bank13B2.Prefix V q i b →
      ∀ p, V.mem p P → V.mem p A → Rise.Fits V L i b p →
        ∃ y, Regulated ordr A y t ∧ Bank13B2.Prefix V y i b ∧ Refines (internalOrder ordr) y p

include sys ct ht lim rd in
theorem flexible [Countable V.obj] (reg : Regulated (cut_order sys.iter.orderOn ct) A q t) :
    Adjustable (cut_order sys.iter.orderOn ct) A q t :=
  ⟨reg,fun _ ti ia _ pr => fun _ =>
    resume sys ct ht lim rd ti ia (reg.2.2.1 _ ti) pr (prepared_at sys ct ht reg ti pr)⟩

include sys ct ht lim rd in
theorem remaster [Countable V.obj] (pos : V.mem V.empty t)
    (coords : V.sub t A) (pa : V.mem p A)
    (le : Refines (internalOrder (cut_order sys.iter.orderOn ct)) q p)
    (win : Window (cut_order sys.iter.orderOn ct) A q (V.succ V.empty)) :
    let o := cut_order sys.iter.orderOn ct
    ∃ y b, Adjustable o A y t ∧ Refines (internalOrder o) y p ∧
      Bank13B2.Prefix V q (V.succ V.empty) b ∧ Bank13B2.Prefix V y (V.succ V.empty) b := by
  have ti := lim _ pos
  obtain ⟨b,pr⟩ := prefix_exists V q (V.succ V.empty)
  obtain ⟨x,s⟩ := prefix_exists V p (V.succ V.empty)
  have oi := ord_mem (ord_mem V.laws.omegaTwo_spec.1.1 ht) ti
  have fits : Rise.Fits V L (V.succ V.empty) b p :=
    ⟨x,s,restrict_edge sys.iter oi ((ct _).mp le.2.1).1 ((ct _).mp le.1).1 le.2.2 pr s⟩
  obtain ⟨y,u,v,e⟩ := resume sys ct ht lim rd ti (coords _ ti) win pr
    (prepared_one _ _ _ _ _) le.2.1 pa fits
  exact ⟨y,b,flexible sys ct ht lim rd u,e,pr,v⟩

end IU13B1.PairedCuts
