import IU4101ThirdPrefixCircuit
import IU4101TopExtensional

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101NumericBorel IU4101SignedBasis
open IU4101ThirdPrefixCircuit IU4101ThirdPrefixNames IU4101ThirdAlphabet IU4101ThirdRecords
open IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRecords IU4101PackedEquality IU4101SymbolEqualityCircuit
open IU4101TopExtensional IU4101ChartLift Classical
noncomputable section
namespace IU4101ThirdSymbolBorel
universe u
variable {M : Model.{u}} {C R : M.obj} {Γ : Type u} {A : Ctx M Γ}
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 25000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem first_symbol_presented (P : RawPlan M) (basis : Refined P C R)
    {z i : M.obj} (za : M.mem z P.a) (ia : M.mem i P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) :
    Presented R P.X (fun x q => symbolAt z i x (lo q) = symbolAt z i x (hi q)) := by
  obtain ⟨E,L,me,ml,well,go⟩ := actual_symbol_equality_circuit P basis za zv ia si
  refine ⟨E,L,fun q => symbolEq (lo q) (hi q),fun q => (Num.const _).cp (q.lo.cp q.hi),
    me,ml,well,fun x xX => ?_⟩
  obtain ⟨v,e,f⟩ := go x xX
  exact ⟨v,e,fun k => f (lo k) (hi k)⟩

def IsMarker (k : N M) := k ≠ 0 ∧ lo (pred k) = 0
def IsActual (k : N M) := k ≠ 0 ∧ lo (pred k) ≠ 0

theorem marker_code {k : Γ → N M} (d : Num A k) : IU823FO.D A (fun t => IsMarker (k t)) :=
  (d.eq (Num.const 0)).neg.and (d.pred.lo.eq (Num.const 0))

theorem actual_code {k : Γ → N M} (d : Num A k) : IU823FO.D A (fun t => IsActual (k t)) :=
  (d.eq (Num.const 0)).neg.and (d.pred.lo.eq (Num.const 0)).neg

private theorem symbol2_eq (z i j x : M.obj) (a b : N M) :
    symbol2At z i j x a = symbol2At z i j x b ↔
      (a = 0 ∧ b = 0) ∨
      (IsMarker a ∧ IsMarker b ∧ symbolAt z i x (hi (pred a)) = symbolAt z i x (hi (pred b))) ∨
      (IsActual a ∧ IsActual b ∧
        SelectedFirst z i x (read M (read M x j) (hi (pred a)).v) =
          SelectedFirst z i x (read M (read M x j) (hi (pred b)).v)) := by
  have num01 : (0 : N M) ≠ 1 := nz.symm
  have num02 : (0 : N M) ≠ S 1 := (sn _).symm
  have num12 : (1 : N M) ≠ S 1 := ne_of_lt (next _)
  have d01 : (0 : N M).v ≠ (1 : N M).v := fun h => num01 (N.ext h)
  have d02 : (0 : N M).v ≠ (S (1 : N M)).v := fun h => num02 (N.ext h)
  have d12 : (1 : N M).v ≠ (S (1 : N M)).v := fun h => num12 (N.ext h)
  have pp (k l u v : M.obj) : M.ordered k u = M.ordered l v ↔ k = l ∧ u = v := by
    refine ⟨op_inj,?_⟩
    rintro ⟨rfl,rfl⟩
    rfl
  unfold symbol2At IsMarker IsActual
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
  by_cases hpa : lo (pred a) = 0 <;> by_cases hpb : lo (pred b) = 0 <;>
    simp [ha,hb,hpa,hpb,dummySymbol,markerSymbol,actualSymbol,pp,d01,d02,d12,Ne.symm d01,Ne.symm d02,Ne.symm d12]

/-- Actual founded equality tests for the three tagged sectors of the
    second-successor alphabet. No enumeration index is treated as its value. -/
theorem top_symbol_presented (P : RawPlan M) (basis : Refined P C R)
    {z i j : M.obj} (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j) :
    Presented R P.X (fun x q => symbol2At z i j x (lo q) = symbol2At z i j x (hi q)) := by
  let f := fun k : N M => cp (hi (pred (lo k))) (hi (pred (hi k)))
  have df : MapCode f := fun q => q.lo.pred.hi.cp q.hi.pred.hi
  have a := Presented.static P basis (B:=fun q => lo q = 0 ∧ hi q = 0)
    (fun q => (q.lo.eq (Num.const 0)).and (q.hi.eq (Num.const 0)))
  have b := (Presented.static P basis (B:=fun q => IsMarker (lo q) ∧ IsMarker (hi q))
    (fun q => (marker_code q.lo).and (marker_code q.hi))).and
    ((first_symbol_presented P basis za ia zv si).pull df)
  have c := (Presented.static P basis (B:=fun q => IsActual (lo q) ∧ IsActual (hi q))
    (fun q => (actual_code q.lo).and (actual_code q.hi))).and
    ((actual_second_mask_equality P basis za ia ja zv si sj).pull df)
  refine (a.or (b.or c)).congr (fun x _ q => ?_)
  simpa [f,and_assoc] using (symbol2_eq z i j x (lo q) (hi q)).symm

end IU4101ThirdSymbolBorel
