import IU4101ThirdAddressArithmetic

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101NumericBorel IU4101SignedBasis
open IU4101ThirdAlphabet IU4101ThirdProfile IU4101FirstSuccessorAlphabet IU4101ThirdSymbolBorel IU4101ThirdDigitBorel
open IU4101ThirdTopPlacement IU4101ThirdAddressArithmetic IU4101ChartLift IU4101MiddleLabel
open IU4101EdgeArithmetic (reply)
open Classical
noncomputable section
namespace IU4101ThirdEdge
universe u
variable {M : Model.{u}} {C R : M.obj}
set_option maxHeartbeats 28000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

private theorem pair_inside {i j n : N M} (ih : i < n) (jh : j < n) :
    cp i j < S (cp n n) :=
  IU823FO.trans (cp_lt (tll (strictR _ jh) (monoL _ (le_of_lt ih)))) (next _)

def namesSample (z i x : M.obj) (n : N M) :=
  tab (S (cp n n)) (fun w => if symbolAt z i x (lo w) = symbolAt z i x (hi w) then 1 else 0)

def digitSample (z i j x : M.obj) (n : N M) :=
  tab (S (cp n n)) (fun w => rank2Digit (symbol2At z i j x (lo w)) (symbolAt z i x (hi w)))

theorem sample_good (z i j x : M.obj) (n : N M) :
    Good z i j x n (namesSample z i x n) (digitSample z i j x n) := by
  have dn : Inside (fun w : N M => if symbolAt z i x (lo w) = symbolAt z i x (hi w) then (1 : N M) else 0) := by
    let w := Num.norm (V.root M)
    exact graph_exists (Num.cond ((symbol_at_code (V.const z) (V.const i) (V.const x) w.lo).eq
      (symbol_at_code (V.const z) (V.const i) (V.const x) w.hi)) (Num.const 1) (Num.const 0))
  have dd : Inside (fun w : N M => rank2Digit (symbol2At z i j x (lo w)) (symbolAt z i x (hi w))) := by
    let w := Num.norm (V.root M)
    exact graph_exists (rank2_digit_code (symbol2_at_code (V.const z) (V.const i) (V.const j) (V.const x) w.lo)
      (symbol_at_code (V.const z) (V.const i) (V.const x) w.hi))
  intro a b ha hb
  constructor
  · unfold reply namesSample
    rw [look_tab dn (pair_inside ha hb),lo_cp,hi_cp]
    by_cases h : symbolAt z i x a = symbolAt z i x b <;> simp [h,nz.symm]
  · unfold DReply digitSample
    rw [look_tab dd (pair_inside ha hb),lo_cp,hi_cp]

theorem actual_good_transcript (P : RawPlan M) (basis : Refined P C R)
    {z i j : M.obj} (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j) :
    Presented R P.X (fun x q => Good z i j x (lo q) (lo (hi q)) (hi (hi q))) := by
  let p := fun k : N M => cp (lo (hi k)) (hi (hi k))
  let d := fun k : N M => cp (p k) (DReply (hi (hi (lo k))) (lo (hi k)) (hi (hi k)))
  have sym := (first_symbol_presented P basis za ia zv si).pull (f:=p) (fun k => k.hi.lo.cp k.hi.hi)
  have name := Presented.static P basis (B:=fun k => reply (lo (hi (lo k))) (lo (hi k)) (hi (hi k)))
    (fun k => reply_code k.lo.hi.lo k.hi.lo k.hi.hi)
  have digit := (actual_digit P basis za ia ja zv si sj).pull (f:=d)
    (fun k => (k.hi.lo.cp k.hi.hi).cp (dreply_code k.lo.hi.hi k.hi.lo k.hi.hi))
  have eq := (name.neg.or sym).and (sym.neg.or name)
  refine ((eq.and digit).all_where
    (Rel:=fun q k => q = lo k ∧ lo (hi k) < lo q ∧ hi (hi k) < lo q)
    (fun q k => (q.eq k.lo).and ((k.hi.lo.lt q.lo).and (k.hi.hi.lt q.lo)))).congr (fun x _ q => ?_)
  constructor
  · intro e a b ha hb
    have h := e (cp q (cp a b)) ⟨(lo_cp _ _).symm,by simpa using ha,by simpa using hb⟩
    simp only [p,d,lo_cp,hi_cp] at h
    exact ⟨⟨fun r => h.1.1.resolve_left (fun s => s r),
      fun s => h.1.2.resolve_left (fun r => r s)⟩,h.2.symm⟩
  · rintro e k ⟨rfl,ha,hb⟩
    have h := e _ _ ha hb
    simp only [p,d,lo_cp,hi_cp]
    exact ⟨⟨or_iff_not_imp_left.mpr (fun r => h.1.mp (not_not.mp r)),
      or_iff_not_imp_left.mpr (fun r => h.1.mpr (not_not.mp r))⟩,h.2.symm⟩

/-- Exact source-varying Borel read of the common-table rank-two edge,
    evaluating genuine answers on a finite internally coded transcript. -/
theorem actual_top_edge (P : RawPlan M) (basis : Refined P C R)
    {z i j : M.obj} (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (r : N M) (table : Real M) :
    Presented R P.X (fun x q => bit table (edgeIndex2 z i j x r (lo q) (hi q)) = 1) := by
  let p := fun k : N M => cp (bound (lo (lo k)) (hi (lo k))) (hi k)
  let t := fun k : N M => bit table (simAddress (lo (hi k)) (hi (hi k)) r (lo (lo k)) (hi (lo k))) = 1
  have a := (actual_good_transcript P basis za ia ja zv si sj).pull (f:=p)
    (fun k => (((middle_word_code k.lo.lo).cp k.lo.hi).s).cp k.hi)
  have b := Presented.static P basis (B:=t)
    (fun k => ((RV.const table).bit.call (sim_address_code k.hi.lo k.hi.hi (Num.const r) k.lo.lo k.lo.hi)).eq (Num.const 1))
  refine ((a.and b).exists_where (Rel:=fun a k => a = lo k) (fun a k => a.eq k.lo)).congr (fun x _ q => ?_)
  constructor
  · rintro ⟨k,rfl,g,h⟩
    have g : Good z i j x (bound (lo (lo k)) (hi (lo k))) (lo (hi k)) (hi (hi k)) := by
      simpa only [p,lo_cp,hi_cp] using g
    exact (sim_address_exact g r) ▸ h
  · intro h
    let n := bound (lo q) (hi q)
    let m := namesSample z i x n
    let d := digitSample z i j x n
    have good : Good z i j x n m d := sample_good z i j x n
    refine ⟨cp q (cp m d),(lo_cp _ _).symm,?_⟩
    have h' : bit table (simAddress m d r (lo q) (hi q)) = 1 :=
      (sim_address_exact good r).symm ▸ h
    simpa only [p,t,lo_cp,hi_cp] using And.intro good h'

end IU4101ThirdEdge
