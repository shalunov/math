import IU4101ThirdRecordBorel

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101NumericBorel IU4101SignedBasis
open IU4101ThirdPrefixCircuit IU4101ThirdPrefixNames IU4101ThirdAlphabet IU4101ThirdProfile
open IU4101FirstSuccessorAlphabet IU4101FirstSuccessorRestriction IU4101ThirdSymbolBorel IU4101ChartLift
open IU4101SymbolEqualityCircuit (kind kind_code)
open IU4101EdgeArithmetic (tag_exact)
open IU4101SuccessorCircuit (t2)
open Classical
noncomputable section
namespace IU4101ThirdDigitBorel
universe u
variable {M : Model.{u}} {C R : M.obj} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 22000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem top_tag (z i j x : M.obj) (p : N M) : tag (symbol2At z i j x p) = kind p := by
  unfold symbol2At kind
  split
  · simp only [tag_dummy]
  · split
    · simp only [tag_marker]
    · simp only [tag_actual,t2]

def HasOne (q : N M) :=
  IsMarker (lo q)

def HasTwo (q : N M) :=
  IsActual (lo q) ∧ IsActual (hi q)

theorem rank_digit_expr (z i j x : M.obj) (a b : N M) :
    rank2Digit (symbol2At z i j x a) (symbolAt z i x b) =
      (if IsMarker a ∧ symbolAt z i x (hi (pred a)) = symbolAt z i x b then 1
       else if IsActual a ∧ IsActual b ∧ HitsFirst z i j x (hi (pred a)) (hi (pred b)) then S 1 else 0) := by
  have n20 : S (1 : N M) ≠ 0 := sn _
  have n12 : (1 : N M) ≠ S 1 := ne_of_lt (next _)
  by_cases a0 : a = 0
  · simp [symbol2At,a0,IsMarker,IsActual,rank2Digit,digit,tag_dummy,n20.symm]
  · by_cases aM : lo (pred a) = 0
    · simp [symbol2At,a0,aM,IsMarker,IsActual,rank2_marker]
    · by_cases b0 : b = 0
      · simp [symbol2At,a0,aM,IsMarker,IsActual,rank2Digit,tag_actual,symbolAt,b0,tag_dummy,n20.symm]
      · by_cases bM : lo (pred b) = 0
        · simp [symbol2At,a0,aM,IsMarker,IsActual,rank2Digit,tag_actual,symbolAt,b0,bM,tag_marker,n12]
        · simp [symbol2At,a0,aM,IsMarker,IsActual,symbolAt,b0,bM,actual_rank2_digit,HitsFirst,FirstValue]

def TwoTest (z i j x : M.obj) (q : N M) :=
  IsActual (lo q) ∧ IsActual (hi q) ∧ HitsFirst z i j x (hi (pred (lo q))) (hi (pred (hi q)))

theorem actual_digit (P : RawPlan M) (basis : Refined P C R) {z i j : M.obj}
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j) :
    Presented R P.X (fun x q => rank2Digit (symbol2At z i j x (lo (lo q))) (symbolAt z i x (hi (lo q))) = hi q) := by
  let one := (Presented.static P basis (B:=HasOne) (fun d => marker_code d.lo)).and
    ((first_symbol_presented P basis za ia zv si).pull (f:=fun q => cp (hi (pred (lo q))) (hi q))
      (fun d => d.lo.pred.hi.cp d.hi))
  let two : Presented R P.X (fun x q => TwoTest z i j x q) := ((Presented.static P basis (B:=HasTwo)
    (fun d => (actual_code d.lo).and (actual_code d.hi))).and
    ((actual_second_mask_membership P basis za ia ja zv si sj).pull
      (f:=fun q => cp (hi (pred (lo q))) (hi (pred (hi q)))) (fun d => d.lo.pred.hi.cp d.hi.pred.hi))).congr
        (fun x _ q => by unfold HasTwo TwoTest; simp only [lo_cp,hi_cp,and_assoc])
  have a := one.pull (f:=lo) (fun d => d.lo)
  have b := two.pull (f:=lo) (fun d => d.lo)
  have c₁ := Presented.static P basis (B:=fun q => hi q = 1) (fun d => d.hi.eq (Num.const 1))
  have c₂ := Presented.static P basis (B:=fun q => hi q = S 1) (fun d => d.hi.eq (Num.const (S 1)))
  have c₀ := Presented.static P basis (B:=fun q => hi q = 0) (fun d => d.hi.eq (Num.const 0))
  refine ((a.and c₁).or (((a.neg.and b).and c₂).or ((a.neg.and b.neg).and c₀))).congr (fun x _ q => ?_)
  rw [rank_digit_expr]
  unfold HasOne TwoTest
  simp only [lo_cp,hi_cp]
  by_cases h₁ : IsMarker (lo (lo q)) ∧ symbolAt z i x (hi (pred (lo (lo q)))) = symbolAt z i x (hi (lo q))
  · simp [h₁]; exact eq_comm
  · by_cases h₂ : IsActual (lo (lo q)) ∧ IsActual (hi (lo q)) ∧
        HitsFirst z i j x (hi (pred (lo (lo q)))) (hi (pred (hi (lo q))))
    · simp [h₁,h₂]; exact eq_comm
    · simp [h₁,h₂]; exact eq_comm

end IU4101ThirdDigitBorel
