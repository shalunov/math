import IUGregoryActualOmegaModelBoundedBorel
import IUGregoryNativeRawCollectionStock
import IUGregoryRawInternalUnionStock
import IUGregoryWFRankCollection
import IUGregoryNativeOmegaStandardStock

open Set Function MeasureTheory
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

/-- All fields of the book-side ambient validator are countable
code fields. The candidate order of rank values may be ill-founded.
It need not be the external order of the Nat *addresses*. -/
structure RawOmegaRankCode where
  mem : ℕ→ℕ→Bool
  nums : ℕ→ℕ
  omega : ℕ
  rank : ℕ→ℕ
  rankLE : ℕ→ℕ→Bool

namespace RawOmegaRankCode

def R (c : RawOmegaRankCode) (a b : ℕ) : Prop := rawMem c.mem a b

def LEread (c : RawOmegaRankCode) (a b : ℕ) : Prop := c.rankLE a b=true

def LTread (c : RawOmegaRankCode) (a b : ℕ) : Prop := c.LEread a b ∧ ¬c.LEread b a

def IsRankOrder (c : RawOmegaRankCode) : Prop :=
  (∀ a,c.LEread a a) ∧ (∀ a b d,c.LEread a b→c.LEread b d→c.LEread a d) ∧
  (∀ a b,c.LEread a b→c.LEread b a→a=b) ∧ (∀ a b,c.LEread a b ∨ c.LEread b a)

def Datum (c : RawOmegaRankCode) (n : ℕ) (q : DeltaFormula (n+2))
    (s : Fin n→ℕ) (x y : ℕ) : Prop := q.realize c.R (Fin.append s ![x,y])

def Minimum (c : RawOmegaRankCode) (n : ℕ) (q : DeltaFormula (n+2))
    (s : Fin n→ℕ) (x y : ℕ) : Prop :=
  c.Datum n q s x y ∧ ∀ z,c.Datum n q s x z → c.LEread (c.rank y) (c.rank z)

def ExactNativeAxioms (c : RawOmegaRankCode) : Prop :=
  OmegaStandard c.mem c.nums c.omega ∧
  (∀ a b,(∀ i,c.R i a↔c.R i b)→a=b) ∧
  (∀ a b,∃ p,ModelsSetPair c.R p a b) ∧
  SeparatesBoundedPredicates c.R ∧
  HasInternalUnion c.R ∧ c.IsRankOrder ∧
  (∀ a b,c.R a b→c.LTread (c.rank a) (c.rank b)) ∧
  (∀ b a,c.LTread a (c.rank b)→∃ x,c.R x b ∧ c.LEread a (c.rank x)) ∧
  ∀ n q s,CollectsStrongly c.R (c.Minimum n q s)

/-- The genuine field order transported to a fresh rank type,
so there is no chance of changing the ambient natural syntax order. -/
@[instance_reducible] noncomputable def decodedRankOrder (c : RawOmegaRankCode) (h : c.IsRankOrder) :
    LinearOrder (ULift.{0} ℕ) :=
  let ofRankRead {A : Type}
      (r : A → A → Prop)
      (refl : ∀ a, r a a)
      (trans : ∀ a b d, r a b → r b d → r a d)
      (antisymm : ∀ a b, r a b → r b a → a = b)
      (total : ∀ a b, r a b ∨ r b a) : LinearOrder A :=
    let pre : Preorder A :=
      { toLE := ⟨r⟩
        toLT := ⟨fun a b => r a b ∧ ¬ r b a⟩
        le_refl := refl
        le_trans := trans
        lt_iff_le_not_ge := fun _ _ => Iff.rfl }
    let part : PartialOrder A := { toPreorder := pre, le_antisymm := antisymm }
    let dle : @DecidableLE A pre.toLE := fun a b => Classical.propDecidable (r a b)
    let dlt : @DecidableLT A pre.toLT := @decidableLTOfDecidableLE A pre dle
    let deq : DecidableEq A := @decidableEqOfDecidableLE A part dle
    { toPartialOrder := part
      le_total := total
      toDecidableLE := dle
      toDecidableLT := dlt
      toDecidableEq := deq
      toMin := ⟨@minDefault A pre.toLE dle⟩
      toMax := ⟨@maxDefault A pre.toLE dle⟩
      toOrd := ⟨fun a b => @compareOfLessAndEq A a b pre.toLT (dlt a b) deq⟩
      min_def := fun _ _ => rfl
      max_def := fun _ _ => rfl
      compare_eq_compareOfLessAndEq := fun _ _ => rfl }
  ofRankRead (fun a b : ULift.{0} ℕ => c.LEread a.down b.down)
    (fun a => h.1 a.down)
    (fun a b d => h.2.1 a.down b.down d.down)
    (fun a b hl hr => ULift.ext (h.2.2.1 a.down b.down hl hr))
    (fun a b => h.2.2.2 a.down b.down)

end RawOmegaRankCode
end InvariantsUniversality.GregoryFragment
