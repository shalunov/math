import WeftInternal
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

open FirstOrder

/-- Universal closure with one witness variable, in the slot order of
the pure-membership validator. -/
noncomputable def silverEvery (f : SilverLanguage.Formula (Fin 2)) : SilverLanguage.Sentence :=
  let slots : Fin 2 → (Empty ⊕ Fin 1) ⊕ Fin 1 := ![.inl (.inr 0), .inr 0]
  ((f.relabel slots).iExs (Fin 1)).iAlls (Fin 1)

def silverAt (V : ZFCModel.{0}) (f : SilverLanguage.Formula (Fin 2)) (x a : V.obj) :=
  @Language.Formula.Realize SilverLanguage V.obj (silverStructure V) _ f ![x,a]

theorem silver_every (V : ZFCModel.{0}) (f : SilverLanguage.Formula (Fin 2)) :
    silverHolds V (silverEvery f) ↔ ∀ x, ∃ a, silverAt V f x a := by
  let := silverStructure V
  let r : Fin 2 → (Empty ⊕ Fin 1) ⊕ Fin 1 := ![.inl (.inr 0),.inr 0]
  have h (x a : Fin 1 → V.obj) :
      Sum.elim (Sum.elim (default : Empty → V.obj) x) a ∘ r = ![x 0,a 0] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rw [Fin.eq_zero i]; rfl
  simp only [silverHolds,Language.Sentence.Realize,silverEvery,Language.Formula.realize_iAlls,
    Language.Formula.realize_iExs,Language.Formula.realize_relabel]
  change (∀ x : Fin 1 → V.obj, ∃ a : Fin 1 → V.obj, f.Realize
    (Sum.elim (Sum.elim (default : Empty → V.obj) x) a ∘ r)) ↔ _
  simp only [h]
  exact ⟨fun k x => by obtain ⟨a,p⟩ := k ![x]; exact ⟨a 0,p⟩,
    fun k x => by obtain ⟨a,p⟩ := k (x 0); exact ⟨![a],p⟩⟩

def silverBinary (f : SilverLanguage.Formula (Fin 2)) := silverCode f Fin.val Fin.elim0

theorem silver_binary (f : SilverLanguage.Formula (Fin 2)) (x a : V.obj) :
    (silverBinary f).holds V.mem (push x (V.env a)) ↔ silverAt V f x a := by
  refine silver_realize f Fin.val ![x,a] _ ?_
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rw [Fin.eq_zero i]; rfl

end IU13B2.Dyadic.InternalTree.Loom
