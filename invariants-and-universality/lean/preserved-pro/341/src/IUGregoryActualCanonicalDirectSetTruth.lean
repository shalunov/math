import IUGregoryCanonicalFragmentLanguageCore
import IUGregoryActualCanonicalSharedTypedRawShape

open Set Function
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment

inductive DirectSetTruth {A : Type u} {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ)
    (atom neg binder all : ℕ) (base : ℕ) (I : RelationTape A) :
    (d : ℕ) → ℕ → (Fin (base+d)→A) → Bool → Prop
  | atomNode {d x k sym : ℕ} {e : Fin k→Fin (base+d)} {t : Fin (base+d)→A} {b : Bool} :
      TypedRawAtomTape (E:=E) nums x atom sym e → (b=true ↔ I k sym (t ∘ e)) →
      DirectSetTruth nums atom neg binder all base I d x t b
  | negNode {d x a : ℕ} {t : Fin (base+d)→A} {b : Bool} :
      ModelsSetPair (rawMem E) x neg a → DirectSetTruth nums atom neg binder all base I d a t b →
      DirectSetTruth nums atom neg binder all base I d x t (!b)
  | binderYes {d x a : ℕ} {t : Fin (base+d)→A} {v : A} :
      ModelsSetPair (rawMem E) x binder a →
      DirectSetTruth nums atom neg binder all base I (d+1) a (Fin.snoc t v) true →
      DirectSetTruth nums atom neg binder all base I d x t true
  | binderNo {d x a : ℕ} {t : Fin (base+d)→A} :
      ModelsSetPair (rawMem E) x binder a →
      (∀ v, DirectSetTruth nums atom neg binder all base I (d+1) a (Fin.snoc t v) false) →
      TypedDirectSetCode (E:=E) nums atom neg binder all base (d+1) a →
      DirectSetTruth nums atom neg binder all base I d x t false
  | allYes {d x c : ℕ} {t : Fin (base+d)→A} :
      ModelsSetPair (rawMem E) x all c →
      (∀ a, rawMem E a c → DirectSetTruth nums atom neg binder all base I d a t true) →
      DirectSetTruth nums atom neg binder all base I d x t true
  | allNo {d x c a : ℕ} {t : Fin (base+d)→A} :
      ModelsSetPair (rawMem E) x all c → rawMem E a c →
      DirectSetTruth nums atom neg binder all base I d a t false →
      (∀ a, rawMem E a c → TypedDirectSetCode (E:=E) nums atom neg binder all base d a) →
      DirectSetTruth nums atom neg binder all base I d x t false

structure DirectSyntaxTags {D : Type u} (R : D→D→Prop) (atom unary all : D) : Prop where
  atom_not_unary : ¬ R atom unary
  all_not_unary : ¬ R all unary
  atom_ne_all : atom ≠ all

end InvariantsUniversality.GregoryFragment
