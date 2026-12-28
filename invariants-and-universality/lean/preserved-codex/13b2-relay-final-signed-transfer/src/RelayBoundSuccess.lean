import RelayBoundGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def rawSignal (V : ZFCModel.{0}) (o π T i a F d j k n : V.obj) :=
  ∃ m, V.mem m o ∧ (∃ p, V.mem p F ∧ Wire V T i a m p) ∧ Position V π d j k n m

def checkPower (V : ZFCModel.{0}) (o z u π T i a F t : V.obj) :=
  (∀ n, V.mem n o → rawSignal V o π T i a F z z z n → Bit V π t a n) ∧
    ∀ j, V.mem j o → ∃ k, V.mem k o ∧ ¬∃ n, V.mem n o ∧ Bit V π t a n ∧
      rawSignal V o π T i a F u j k n

theorem rawSignal_iff {o : V.obj} (d : Values V o T i a F r) :
    rawSignal V o π T i a F z j k n ↔ MarkedBit V π r z j k n :=
  ⟨fun ⟨m,h,b,c⟩ => ⟨m,(d.2 m h).mpr b,c⟩,
    fun ⟨m,b,c⟩ => ⟨m,d.1 m b,(d.2 m (d.1 m b)).mp b,c⟩⟩

theorem power_iff {o : V.obj} (d : Values V o T i a F r) (c : Column V o π t a s) :
    checkPower V o z u π T i a F t ↔ Execute V o z u π r s := by
  apply and_congr
  · exact forall_congr' fun n => imp_congr_right fun h =>
      imp_congr (rawSignal_iff d) (c.2 n h).symm
  exact forall_congr' fun _ => imp_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => not_congr
    (exists_congr fun n => ⟨fun ⟨b,f,m⟩ => ⟨(c.2 n b).mpr f,(rawSignal_iff d).mp m⟩,
      fun ⟨f,m⟩ => ⟨c.1 n f,(c.2 n (c.1 n f)).mp f,(rawSignal_iff d).mpr m⟩⟩)

theorem success_iff {o : V.obj} :
    checkPower V o z u π T i a F t ↔ Success V o z u π T i a F t := by
  constructor
  · intro h
    obtain ⟨r,v⟩ := V.cut o (push T (push i (push a (V.env F))))
      (fun b => ∃ j, V.mem j (b 4) ∧ Wire V (b 1) (b 2) (b 3) (b 0) j)
      (by unfold Wire; int16410)
    obtain ⟨s,w⟩ := V.cut o (push π (push t (V.env a)))
      (fun b => Bit V (b 1) (b 2) (b 3) (b 0)) (by unfold Bit Address; int16410)
    have l : Values V o T i a F r := ⟨fun n x => ((v n).mp x).1,
      fun n x => (v n).trans (and_iff_right x)⟩
    have g : Column V o π t a s := ⟨fun n x => ((w n).mp x).1,
      fun n x => (w n).trans (and_iff_right x)⟩
    exact ⟨r,s,l,g,(power_iff l g).mp h⟩
  exact fun ⟨_,_,f,c,d⟩ => (power_iff f c).mpr d

end IU13B2.Dyadic.InternalTree.Loom
