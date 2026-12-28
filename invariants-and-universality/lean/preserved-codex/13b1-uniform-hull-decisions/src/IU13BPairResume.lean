import IU13BPairContinue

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


theorem under_time (o : V.Ordinal t) (ct : Cut V P t J) (ki : V.mem k t)
    (ck : Cut V P k Q) : Cut V J k Q := by
  intro x
  exact (ck _).trans ⟨fun r => ⟨(ct _).mpr ⟨r.1,early_mono (o.1 _ ki) r.2⟩,r.2⟩,
    fun r => ⟨((ct _).mp r.1).1,r.2⟩⟩

theorem prepared_one (V : ZFCModel.{0}) (P L A b : V.obj) :
    Prepared V P L A (V.succ V.empty) b := by
  intro k h _ l
  rcases h with h|rfl
  · rcases (V.mem_succ _ _).mp h with h|rfl
    · exact (V.laws.empty_spec _ h).elim
    obtain ⟨x,m⟩ := l.1
    exact (V.laws.empty_spec _ m).elim
  obtain ⟨x,m,n⟩ := l.2 _ ((V.mem_succ _ _).mpr (.inr rfl))
  rcases (V.mem_succ _ _).mp m with h|rfl
  · exact (V.laws.empty_spec _ h).elim
  exact (not_self n).elim

include sys ct ht in
theorem prepared_at (reg : Regulated (cut_order sys.iter.orderOn ct) A q t) (ti : V.mem i t)
    (pr : Bank13B2.Prefix V q i b) : Prepared V P L A i b := by
  intro k l ka interior Q ck y py
  have o := ord_mem V.laws.omegaTwo_spec.1.1 ht
  have kt := l.elim (fun u => o.1 _ ti _ u) (fun u => u.symm ▸ ti)
  have sub : V.sub k i := l.elim (fun u => (ord_mem o ti).1 _ u) (fun u _ v => u ▸ v)
  exact reg.2.2.2 _ kt ka interior Q (under_time o ct kt ck) _
    ((Bank13B2.shorten pr sub).mp py)

include sys ct ht lim rd in
theorem resume [Countable V.obj] (ti : V.mem i t) (ia : V.mem i A)
    (cut : Window (cut_order sys.iter.orderOn ct) A q i)
    (pr : Bank13B2.Prefix V q i b) (prepared : Prepared V P L A i b)
    (mp : V.mem p J) (pa : V.mem p A) (fits : Rise.Fits V L i b p) :
    let ordr := cut_order sys.iter.orderOn ct
    ∃ y, Regulated ordr A y t ∧ Bank13B2.Prefix V y i b ∧ Refines (internalOrder ordr) y p := by
  obtain ⟨Q,c⟩ := cut_exists V P i
  have nb := (cut Q (under_time (ord_mem V.laws.omegaTwo_spec.1.1 ht) ct ti c) b pr).1
  exact continue_at sys ct ht lim rd ti ia c nb prepared mp pa fits

end IU13B1.PairedCuts
