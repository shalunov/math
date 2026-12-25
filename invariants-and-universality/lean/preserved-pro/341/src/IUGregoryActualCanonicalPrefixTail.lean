import IUGregoryActualCanonicalThreeColumnCategory
import IUGregoryActualFiniteInjectiveCollapse
import Lean.Elab.Tactic.Omega

namespace InvariantsUniversality.GregoryFragment
open Set Function Filter Topology MeasureTheory
open InvariantsUniversality.GregoryCollapse
open scoped Classical Topology

def actualArrayPrefixJoin (n : ℕ) (p : (Fin n → Cantor) × ValueList) : ValueList :=
  fun i => if h : i<n then p.1 ⟨i,h⟩ else p.2 (i-n)

def actualArrayPrefixSplit (n : ℕ) (z : ValueList) :
    (Fin n → Cantor) × ValueList :=
  (fun i => z i.val,fun i => z (n+i))

def actualArrayPrefixHomeo (n : ℕ) : ((Fin n → Cantor) × ValueList) ≃ₜ ValueList where
  toEquiv :=
    ⟨actualArrayPrefixJoin n,actualArrayPrefixSplit n,
      by intro p; apply Prod.ext <;> funext i
         · exact dite_eq_left i.isLt
         · simp [actualArrayPrefixJoin,actualArrayPrefixSplit],
      by intro z; funext i; by_cases h : i<n
         · simp [actualArrayPrefixJoin,actualArrayPrefixSplit,h]
         · have e : n+(i-n)=i := by omega
           simp [actualArrayPrefixJoin,actualArrayPrefixSplit,h,e]⟩
  continuous_toFun := by
    apply continuous_pi
    intro i
    by_cases h : i<n
    · simp only [actualArrayPrefixJoin,dite_eq_left h]
      exact (continuous_apply (⟨i,h⟩ : Fin n)).comp continuous_fst
    · simp only [actualArrayPrefixJoin,dite_eq_right h]
      exact (continuous_apply (i-n)).comp continuous_snd
  continuous_invFun :=
    (continuous_pi fun i : Fin n => continuous_apply i.val).prodMk
      (continuous_pi fun i : ℕ => continuous_apply (n+i))

theorem actualArrayPrefixHomeo_join (n : ℕ) (p : (Fin n→Cantor)×ValueList) :
    actualArrayPrefixHomeo n p = actualArrayPrefixJoin n p := rfl

def actualPrefixRead (p : CollapseCondition Cantor) (z : ValueList) : Prop :=
  ∀ i : Fin p.width,z i.val = p.read i

theorem actualPrefixRead_as_join (p : CollapseCondition Cantor) (z : ValueList)
    (h : actualPrefixRead p z) :
    actualArrayPrefixJoin p.width (p.read,fun i => z (p.width+i)) = z := by
  funext i
  by_cases hi : i < p.width
  · simpa only [actualArrayPrefixJoin,dite_eq_left hi] using (h ⟨i,hi⟩).symm
  · have he : p.width+(i-p.width)=i := by omega
    simp [actualArrayPrefixJoin,hi,he]

/-- Fixing an actual finite physical prefix has the exact remaining
tail space. Callers must produce its genuine open dense section; no
Lusin selection of a completion is hidden inside the definition. -/
def ActualArrayHasGoodSections (U : ℕ → Set ValueList) (Allowed : ℕ → Set Cantor) : Prop :=
  ∀ j (p : CollapseCondition Cantor),
    (∀ i : Fin p.width,p.read i ∈ Allowed (i.val%3)) →
      IsOpen {z | actualArrayPrefixJoin p.width (p.read,z) ∈ U j} ∧
      Dense {z | actualArrayPrefixJoin p.width (p.read,z) ∈ U j}

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actualArrayPrefixHomeo
#print axioms InvariantsUniversality.GregoryFragment.actualPrefixRead_as_join
