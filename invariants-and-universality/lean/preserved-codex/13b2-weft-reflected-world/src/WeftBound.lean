import WeftSilver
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
variable {α : Type} {k : Nat}

theorem silver_term (t : SilverLanguage.Term α) (a : α → Nat) (u : α → V.obj)
    (s : Nat → V.obj) (h : ∀ i, s (a i) = u i) :
    s (a (silverSlot t)) = @Language.Term.realize SilverLanguage V.obj (silverStructure V) α u t := by
  cases t with
  | var i => exact h i
  | func f _ => exact nomatch f

theorem silver_snoc (s : Nat → V.obj) (b : Fin k → Nat) (v : Fin k → V.obj)
    (l : ∀ i, s (b i) = v i) (x : V.obj) (j : Fin (k+1)) :
    push x s ((Fin.snoc (Nat.succ ∘ b) 0 : Fin (k+1) → Nat) j) = (Fin.snoc v x : Fin (k+1) → V.obj) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
    rfl
  · simp only [Fin.snoc_castSucc]
    exact l i

theorem silver_eval (f : SilverLanguage.BoundedFormula α k) (a : α → Nat)
    (b : Fin k → Nat) (u : α → V.obj) (v : Fin k → V.obj) (s : Nat → V.obj)
    (h : ∀ i, s (a i) = u i) (l : ∀ i, s (b i) = v i) :
    (silverCode f a b).holds V.mem s ↔
      @Language.BoundedFormula.Realize SilverLanguage V.obj (silverStructure V) α k f u v := by
  induction f generalizing a u s with
  | falsum => exact Iff.rfl
  | equal t w =>
    have m : ∀ i, s (Sum.elim a b i) = Sum.elim u v i := Sum.rec h l
    exact iff_of_eq (congrArg₂ Eq (silver_term t _ _ s m) (silver_term w _ _ s m))
  | rel r t =>
    have m : ∀ i, s (Sum.elim a b i) = Sum.elim u v i := Sum.rec h l
    obtain ⟨r⟩ := r
    subst r
    exact iff_of_eq (congrArg₂ V.mem (silver_term (t 0) _ _ s m) (silver_term (t 1) _ _ s m))
  | imp f g i j =>
    exact imp_congr (i a b u v s h l) (j a b u v s h l)
  | all f i =>
    refine forall_congr' fun x => i (Nat.succ ∘ a) (Fin.snoc (Nat.succ ∘ b) 0)
      u (Fin.snoc v x) (push x s) (fun j => h j) (silver_snoc s b v l x)

end IU13B2.Dyadic.InternalTree.Loom
