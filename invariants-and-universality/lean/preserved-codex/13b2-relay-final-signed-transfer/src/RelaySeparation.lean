import RelayProduct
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

theorem dSliceSat (V : ZFCModel.{0}) (φ : Formula) (H : Nat) (ι : Nat → Nat) :
    V.D (fun s => Sat V (s H) (fun i => s (ι i)) φ) := by
  induction φ generalizing H ι with
  | eq i j => exact D.equal V _ _
  | mem i j => exact D.atom V _ _
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp a b ih jh => exact (ih _ _).imp (jh _ _)
  | all a ih =>
    simp only [Sat]
    apply D.every
    apply (D.atom V 0 (H+1)).imp
    apply (ih (H+1) (push 0 (fun i => ι i + 1))).congr
    intro r
    have e : (fun i => r (push 0 (fun i => ι i + 1) i)) = push (r 0) (fun i => r (ι i + 1)) := by
      funext i; cases i <;> rfl
    rw [e]

theorem renamed_sat (V : ZFCModel.{0}) (H : V.obj) (s : Nat → V.obj)
    (r : Nat → Nat) (φ : Formula) :
    Sat V H s (IU11121.Extension.rename r φ) ↔ Sat V H (s ∘ r) φ := by
  induction φ generalizing s r with
  | eq | mem | bot => exact Iff.rfl
  | imp a b i j => exact imp_congr (i _ _) (j _ _)
  | all a i =>
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    have e : push x s ∘ push 0 (fun i => r i + 1) = push x (s ∘ r) := by
      funext n; cases n <;> rfl
    exact (i (push x s) _).trans (by rw [e])

def cutSentence (φ : Formula) :=
  ex (.all (iffF (.mem 0 1) (both (.mem 0 2)
    (IU11121.Extension.rename (push 0 (fun i => i + 3)) φ))))

theorem cut_sentence (h : V.isTrans H) (m : V.mem x H) (s : Nat → V.obj) (φ : Formula) :
    Sat V H (push x s) (cutSentence φ) ↔
    ∃ B, V.mem B H ∧ ∀ z, V.mem z B ↔ V.mem z x ∧ Sat V H (push z s) φ := by
  rw [cutSentence,inside_ex]
  refine exists_congr fun B => and_congr_right fun i => ?_
  have step (z) :
      Sat V H (push z (push B (push x s))) (iffF (.mem 0 1) (both (.mem 0 2)
        (IU11121.Extension.rename (push 0 (fun i => i + 3)) φ))) ↔
          (V.mem z B ↔ V.mem z x ∧ Sat V H (push z s) φ) := by
    have e : push z (push B (push x s)) ∘ push 0 (fun i => i + 3) = push z s := by
      funext n; cases n <;> rfl
    rw [inside_iff,inside_both,renamed_sat,e]
    rfl
  constructor
  · intro k z
    exact ⟨fun w => ((step _).mp (k _ (h _ i _ w))).mp w,
      fun w => ((step _).mp (k _ (h _ m _ w.1))).mpr w⟩
  exact fun k z _ => (step z).mpr (k z)

theorem ambient_separates (h : V.isTrans H) (a : allSubsets V H)
    (m : V.mem x H) (s : Nat → V.obj) (φ : Formula) :
    Sat V H (push x s) (cutSentence φ) := by
  obtain ⟨B,b⟩ := V.cut x (push H s)
    (fun r => Sat V (r 1) (fun i => r (push 0 (fun i => i + 2) i)) φ)
    (dSliceSat V φ 1 (push 0 (fun i => i + 2)))
  apply (cut_sentence h m s φ).mpr
  refine ⟨_,a _ m B (fun _ i => ((b _).mp i).1),fun z => (b z).trans ?_⟩
  have e : (fun i => push z (push H s) (push 0 (fun i => i + 2) i)) = push z s := by
    funext n; cases n <;> rfl
  rw [e]; rfl

end IU13B2.Dyadic.InternalTree.Loom
