import IU13BCausalRecursion

namespace IU13B1.Causal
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
variable {δ : Rule}

def Pass (V : ZFCModel.{0}) (W B p : V.obj) :=
  ∀ i v, V.mem i W → V.atPair p i v → V.atPair B i v

def History (V : ZFCModel.{0}) (P W f B i H : V.obj) :=
  ∀ z, V.mem z H ↔ ∃ p, V.mem p P ∧ V.atPair f p z ∧ early V p i ∧ Pass V W B p

def Initial (V : ZFCModel.{0}) (F i X : V.obj) :=
  ∀ r, V.mem r X ↔ V.mem r F ∧ early V r i

theorem passF (W B p : Nat) : Uniform (fun V s => Pass V (s W) (s B) (s p)) := by
  unfold Pass
  packetFO

theorem historyF (P W f B i H : Nat) :
    Uniform (fun V s => History V (s P) (s W) (s f) (s B) (s i) (s H)) := by
  unfold History early support
  packetFO

theorem initialF (F i X : Nat) : Uniform (fun V s => Initial V (s F) (s i) (s X)) := by
  unfold Initial early support
  packetFO

theorem pass_same (e : Same V X Y i) (r : early V p i) :
    Pass V W X p ↔ Pass V W Y p :=
  ⟨fun h j v l u => (e j (r j ⟨v,u⟩) v).mp (h j v l u),
   fun h j v l u => (e j (r j ⟨v,u⟩) v).mpr (h j v l u)⟩

theorem history_same (e : Same V X Y i) :
    History V P W f X i H ↔ History V P W f Y i H := by
  refine forall_congr' fun _ => iff_congr Iff.rfl (exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr_right fun r => pass_same e r)))

end IU13B1.Causal
