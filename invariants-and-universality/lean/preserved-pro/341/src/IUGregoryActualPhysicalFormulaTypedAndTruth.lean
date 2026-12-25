import IUGregoryActualPhysicalHCOriginalNodeReads
import IUGregoryActualLiteralFormulaPhysicalCode
import IUGregoryActualCanonicalDirectSetTruth
import Mathlib.Tactic.Push

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

universe u v
namespace PhysicalHCReading
variable {A : Type u} {E : ℕ→ℕ→Bool} (M : PhysicalHCReading (A:=A) E)
variable (ns : ℕ→A) (hN : ∀ n, M.val (ns n)=HCUniverse.numeral n)

abbrev originalTape {X : Type v} (I : RelationTape X) : RelationTape X :=
  fun k l t => I k (M.nums ns (l+1)) t

private theorem slotCast_snoc {X : Type v} {k n : ℕ}
    (e : k=n) (t : Fin k→X) (a : X) :
    Fin.snoc t a ∘ Fin.cast (congrArg Nat.succ e).symm =
      Fin.snoc (t ∘ Fin.cast e.symm) a := by
  cases e
  rfl

include hN in
theorem physicalSetCode_typed_and_truth {n : ℕ} (p : Formula n) :
    ∀ {base d : ℕ} (eq : base+d=n) {i : A} (_h : M.val i=p.physicalSetCode),
      TypedDirectSetCode (E:=E) (M.nums ns) (M.nums ns 0) (M.nums ns 1)
        (M.nums ns 2) (M.nums ns 3) base d (M.raw i) ∧
      ∀ {X : Type v} (I : RelationTape X)
        (_hEq : ∀ t : Fin 2→X, I 2 (M.nums ns 0) t ↔ t 0=t 1)
        (t : Fin (base+d)→X) (b : Bool),
          (b=true ↔ p.realize (M.originalTape ns I) (t ∘ Fin.cast eq.symm)) →
          DirectSetTruth (E:=E) (M.nums ns) (M.nums ns 0) (M.nums ns 1)
            (M.nums ns 2) (M.nums ns 3) base I d (M.raw i) t b := by
  induction p with
  | @equal n x y =>
    intro base d he i hv
    let v : Fin 2→Fin (base+d) := Fin.cast he.symm ∘ ![x,y]
    have ep : HCUniverse.atomFrame 0 v = HCUniverse.atomFrame 0 ![x,y] := by
      have hg : (fun j : Fin 2=>HCUniverse.orderedPair (HCUniverse.numeral j)
          (HCUniverse.numeral (v j))) =
          fun j : Fin 2=>HCUniverse.orderedPair (HCUniverse.numeral j) (HCUniverse.numeral (![x,y] j)) := by
        funext j
        rfl
      unfold HCUniverse.atomFrame
      rw [hg]
    have atom := M.physical_atom_of_eq ns hN 0 v (hv.trans ep.symm)
    refine ⟨.atomNode atom,fun I hEq t b hb=>?_⟩
    refine .atomNode atom (hb.trans ?_)
    exact (hEq (t ∘ v)).symm
  | @relation n k l e =>
    intro base d he i hv
    let v := Fin.cast he.symm ∘ e
    have ep : HCUniverse.atomFrame (l+1) v = HCUniverse.atomFrame (l+1) e := by
      have hg : (fun j : Fin k=>HCUniverse.orderedPair (HCUniverse.numeral j)
          (HCUniverse.numeral (v j))) =
          fun j : Fin k=>HCUniverse.orderedPair (HCUniverse.numeral j) (HCUniverse.numeral (e j)) := by
        funext j
        rfl
      unfold HCUniverse.atomFrame
      rw [hg]
    have atom := M.physical_atom_of_eq ns hN (l+1) v (hv.trans ep.symm)
    exact ⟨.atomNode atom,fun I _ t b hb=>.atomNode atom hb⟩
  | @neg n p ih =>
    intro base d he i hv
    obtain ⟨j,hj,hPair⟩ := M.physical_body_of_eq ns hN 1 p.physicalSetCode hv
    obtain ⟨ht,hr⟩ := ih he hj
    refine ⟨.negNode hPair ht,fun I hEq t b hb=>?_⟩
    cases b with
    | false =>
      have hReal : p.realize (M.originalTape ns I) (t ∘ Fin.cast he.symm) := by
        by_contra hn
        exact Bool.false_ne_true (hb.mpr hn)
      exact .negNode hPair (hr I hEq t true ⟨fun _=>hReal,fun _=>rfl⟩)
    | true =>
      have hn := hb.mp rfl
      exact .negNode hPair (hr I hEq t false
        ⟨fun h=>False.elim (Bool.false_ne_true h),fun h=>False.elim (hn h)⟩)
  | @existsOne n p ih =>
    intro base d he i hv
    obtain ⟨j,hj,hPair⟩ := M.physical_body_of_eq ns hN 2 p.physicalSetCode hv
    have eS : base+(d+1)=n+1 := congrArg Nat.succ he
    obtain ⟨ht,hr⟩ := ih eS hj
    refine ⟨.binderNode hPair ht,fun I hEq t b hb=>?_⟩
    have eT (a : _) : Fin.snoc t a ∘ Fin.cast eS.symm =
        Fin.snoc (t ∘ Fin.cast he.symm) a := slotCast_snoc he t a
    cases b with
    | false =>
      refine .binderNo hPair (fun a=>hr I hEq (Fin.snoc t a) false ?_) ht
      exact ⟨fun h=>False.elim (Bool.false_ne_true h),fun h=>hb.mpr
        ⟨a,(eT a) ▸ h⟩⟩
    | true =>
      obtain ⟨a,ha⟩ := hb.mp rfl
      exact .binderYes hPair (hr I hEq (Fin.snoc t a) true
        ⟨fun _=>(eT a).symm ▸ ha,fun _=>rfl⟩)
  | @conjunction n ps ih =>
    intro base d he i hv
    let c (j : ℕ) := (ps j).physicalSetCode
    obtain ⟨body,hB,hPair⟩ := M.physical_body_of_eq ns hN 3 (HCUniverse.listed c) hv
    obtain ⟨cover,read⟩ := M.physical_listed_of_eq c hB
    have ht (x : ℕ) (hx : rawMem E x (M.raw body)) :
        TypedDirectSetCode (E:=E) (M.nums ns) (M.nums ns 0) (M.nums ns 1)
          (M.nums ns 2) (M.nums ns 3) base d x := by
      obtain ⟨j,a,rfl,hA⟩ := read x hx
      exact (ih j he hA).1
    refine ⟨.allNode hPair ht,fun I hEq t b hb=>?_⟩
    cases b with
    | true =>
      refine .allYes hPair (fun j hj=>?_ )
      obtain ⟨k,a,rfl,hA⟩ := read j hj
      exact (ih k he hA).2 I hEq t true ⟨fun _=>hb.mp rfl k,fun _=>rfl⟩
    | false =>
      have hn : ¬ ∀ j, (ps j).realize (M.originalTape ns I) (t ∘ Fin.cast he.symm) :=
        fun h=>Bool.false_ne_true (hb.mpr h)
      push Not at hn
      obtain ⟨j,hj⟩ := hn
      obtain ⟨a,hA,hRaw⟩ := cover j
      exact .allNo hPair hRaw ((ih j he hA).2 I hEq t false
        ⟨fun h=>False.elim (Bool.false_ne_true h),fun h=>False.elim (hj h)⟩) ht

end PhysicalHCReading
end InvariantsUniversality.GregoryFragment
