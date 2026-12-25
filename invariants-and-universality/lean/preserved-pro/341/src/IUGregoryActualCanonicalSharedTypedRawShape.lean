import IUGregoryActualCanonicalRawMembershipWFPart

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment
def ModelsSetPair {D : Type u} (R : D → D → Prop) (p x y : D) : Prop :=
  ∃ s t, (∀ a, R a s ↔ a=x) ∧ (∀ a, R a t ↔ a=x ∨ a=y) ∧
    ∀ a, R a p ↔ a=s ∨ a=t

theorem ModelsSetPair.snd_below {D : Type u} {R : D → D → Prop} {p x y : D}
    (h : ModelsSetPair R p x y) : Relation.TransGen R y p := by
  obtain ⟨s,t,_,ht,hp⟩ := h
  exact Relation.TransGen.tail
    (.single ((ht y).mpr (Or.inr rfl))) ((hp t).mpr (Or.inr rfl))

def ModelsIndexGraph {D : Type u} {I : Type v} (R : D → D → Prop)
    (idx val : I → D) (g : D) : Prop :=
  (∀ k, ∃ p, R p g ∧ ModelsSetPair R p (idx k) (val k)) ∧
    (∀ p, R p g → ∃ k, ModelsSetPair R p (idx k) (val k))

def RawAtomFrame {D : Type u} (R : D→D→Prop) (x tag sym dom args : D) : Prop :=
  ∃ p q, ModelsSetPair R x tag p ∧ ModelsSetPair R p sym q ∧ ModelsSetPair R q dom args

def TypedRawAtomTape {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ) {k n : ℕ}
    (x tag sym : ℕ) (args : Fin k→Fin n) : Prop :=
  ∃ g, RawAtomFrame (rawMem E) x tag sym (nums k) g ∧
    ModelsIndexGraph (rawMem E) (fun i : Fin k => nums i) (fun i => nums (args i)) g

inductive TypedDirectSetCode {E : ℕ→ℕ→Bool}
    (nums : ℕ→ℕ) (atom neg binder all : ℕ) (base : ℕ) : ℕ → ℕ → Prop
  | atomNode {d x k sym : ℕ} {e : Fin k→Fin (base+d)} :
      TypedRawAtomTape (E:=E) nums x atom sym e →
      TypedDirectSetCode nums atom neg binder all base d x
  | negNode {d x b : ℕ} : ModelsSetPair (rawMem E) x neg b →
      TypedDirectSetCode nums atom neg binder all base d b →
      TypedDirectSetCode nums atom neg binder all base d x
  | binderNode {d x b : ℕ} : ModelsSetPair (rawMem E) x binder b →
      TypedDirectSetCode nums atom neg binder all base (d+1) b →
      TypedDirectSetCode nums atom neg binder all base d x
  | allNode {d x c : ℕ} : ModelsSetPair (rawMem E) x all c →
      (∀ a, rawMem E a c → TypedDirectSetCode nums atom neg binder all base d a) →
      TypedDirectSetCode nums atom neg binder all base d x

theorem ModelsSetPair.components_unique {D : Type u} {R : D → D → Prop}
    {p x y x' y' : D} (h : ModelsSetPair R p x y) (h' : ModelsSetPair R p x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨s',t',hs',ht',hp'⟩ := h'
  have all (a : D) (ha : R a p) : R x a := by
    rcases (hp a).mp ha with e|e
    · exact e.symm ▸ (hs x).mpr rfl
    · exact e.symm ▸ (ht x).mpr (Or.inl rfl)
  have he : x = x' := (hs' x).mp (all s' ((hp' s').mpr (Or.inl rfl)))
  refine ⟨he,?_⟩
  have hy : R y t := (ht y).mpr (Or.inr rfl)
  have hy' : R y' t' := (ht' y').mpr (Or.inr rfl)
  by_contra e
  have hyx : y = x' := by
    rcases (hp' t).mp ((hp t).mpr (Or.inr rfl)) with et|et
    · exact (hs' y).mp (et ▸ hy)
    · exact ((ht' y).mp (et ▸ hy)).resolve_right e
  have hyx' : y' = x := by
    rcases (hp t').mp ((hp' t').mpr (Or.inr rfl)) with et|et
    · exact (hs y').mp (et ▸ hy')
    · exact ((ht y').mp (et ▸ hy')).resolve_right (Ne.symm e)
  exact e (hyx.trans (he.symm.trans hyx'.symm))

end InvariantsUniversality.GregoryFragment
