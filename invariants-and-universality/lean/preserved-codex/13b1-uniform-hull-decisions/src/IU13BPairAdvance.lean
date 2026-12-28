import IU13BPairPrepared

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


theorem dAdvance (V : ZFCModel.{0}) (P L A i j : Nat) :
    V.D (fun s => Advance V (s P) (s L) (s A) (s i) (s j)) := by
  have master (P L A b : Nat) :=
    (show V.D (fun s => Reading.Master V (s P) (s L) (s A) (s b)) from localD (masterF P L A b) V)
  have fr (P Q L A i b F : Nat) := (show V.D (fun s => Front V (s P) (s Q) (s L) (s A) (s i) (s b) (s F))
    from localD (frontF P Q L A i b F) V)
  have ct (P i Q : Nat) := (show V.D (fun s => Cut V (s P) (s i) (s Q)) from localD (cutF P i Q) V)
  have pr (p i q : Nat) := (show V.D (fun s => Bank13B2.Prefix V (s p) (s i) (s q)) from localD (preF p i q) V)
  have tracks (Q L j q F : Nat) : V.D (fun s => Tracks V (s Q) (s L) (s j) (s q) (s F)) := by
    unfold Tracks Rise.Fits Bank13B2.Prefix
    int16410
  unfold Advance
  repeat first | apply dPrepared | apply master | apply fr | apply ct | apply pr | apply tracks | apply ZFCModel.D.every | apply ZFCModel.D.some | apply ZFCModel.D.imp | apply ZFCModel.D.both

theorem self (it : Iteration V P L T D) (o : V.Ordinal i) : Advance V P L A i i := by
  intro Q R c r b F m z prep
  obtain ⟨q,q₀,h,e⟩ := same_level it o Q R c r b F m z
  have k := (r _).mp q₀.1
  obtain rfl := eq_pre h (earlier_prefix it k.1 k.2)
  exact ⟨_,q₀,h,e,prep⟩

end IU13B1.PairedCuts
