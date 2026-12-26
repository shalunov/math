import IU862NativeFiniteHeadGridDock
import IU862NativeShiftedSlice

/-! Exact physical address stencil for removing row zero. The prefix
cutoffs are genuine least natural codes on the same internal omega,
and the remaining cylinder is the actual tail tape cylinder. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6300000
set_option maxRecDepth 7000

variable {Γ : Type u} {C : Ctx M Γ}

def FirstRowAddr (i : N M) := cp 0 i
def TailRowAddr (i : N M) := cp (S (lo i)) (hi i)

theorem numFirstRowAddr {i : Γ → N M} (di : Num C i) :
    Num C (fun t => FirstRowAddr (i t)) := (Num.const 0).cp di

theorem numTailRowAddr {i : Γ → N M} (di : Num C i) :
    Num C (fun t => TailRowAddr (i t)) := di.lo.s.cp di.hi

theorem firstRowAddr_strict {i j : N M} (h : i < j) : FirstRowAddr i < FirstRowAddr j := by
  apply cp_lt
  rwa [zp,zp]

theorem firstRowAddr_ge (i : N M) : i ≤ FirstRowAddr i := cpR 0 i

theorem inserted_cp_add (a b : N M) : cp (S a) b = plus (cp a b) (S (plus a b)) := by
  unfold cp
  rw [sp,ts,add_assoc (tri (plus a b)) (S (plus a b)) b,
    comm (S (plus a b)) b,← add_assoc]

theorem tailRowAddr_formula (i : N M) :
    TailRowAddr i = plus i (S (plus (lo i) (hi i))) := by
  rw [TailRowAddr,inserted_cp_add,cp_undo_internal]

theorem tailRowAddr_ge (i : N M) : i ≤ TailRowAddr i := by
  rw [tailRowAddr_formula]; exact leP _ _

theorem tailRowAddr_strict {i j : N M} (h : i < j) : TailRowAddr i < TailRowAddr j := by
  have p : plus (lo i) (hi i) ≤ plus (lo j) (hi j) := by
    apply (total _ _).resolve_right
    intro o
    have a := cp_lt o
    rw [cp_undo_internal,cp_undo_internal] at a
    exact ir _ (IU823FO.trans h a)
  rw [tailRowAddr_formula,tailRowAddr_formula]
  have k := strictR (S (plus (lo i) (hi i))) h
  rw [comm (S (plus (lo i) (hi i))) i,comm (S (plus (lo i) (hi i))) j] at k
  exact tll k (monoR j (monoS p))

def AddrPrefixCut (f : Fn M) (n : N M) := IU821FO.minim (fun j => n ≤ f j)

theorem numAddrPrefixCut {f : Γ → Fn M} {n : Γ → N M} (df : FnV C f) (dn : Num C n) :
    Num C (fun t => AddrPrefixCut (f t) (n t)) :=
  IU821FO.minD (dn.up.le (df.up.call (Num.norm (V.last C))))

theorem addrPrefixCut_spec {f : Fn M} (g : Inside f)
    (strict : ∀ {i j}, i < j → f i < f j) (ge : ∀ i, i ≤ f i) (n i : N M) :
    f i < n ↔ i < AddrPrefixCut f n := by
  have small : Machine.Smallest (fun j => n ≤ f j) (AddrPrefixCut f n) :=
    IU821FO.min_spec (fun j => (Num.const n).le ((FnV.fixed g).call j)) ⟨n,ge n⟩
  constructor
  · intro a
    exact (split_lt i (AddrPrefixCut f n)).resolve_right (fun b =>
      (nlt (ll small.1 (b.elim (fun e => .inl (congrArg f e)) (fun l => .inr (strict l))))) a)
  · intro b
    exact (split_lt (f i) n).resolve_right (small.2 i b)

def HeadDepth (n : N M) := AddrPrefixCut FirstRowAddr n
def TailDepth (n : N M) := AddrPrefixCut TailRowAddr n

theorem headAddr_inside : Inside (FirstRowAddr (M:=M)) :=
  graph_exists (numFirstRowAddr (Num.norm (V.root M)))

theorem tailAddr_inside : Inside (TailRowAddr (M:=M)) :=
  graph_exists (numTailRowAddr (Num.norm (V.root M)))

theorem headDepth_spec (n i : N M) : FirstRowAddr i < n ↔ i < HeadDepth n :=
  addrPrefixCut_spec headAddr_inside firstRowAddr_strict firstRowAddr_ge n i

theorem tailDepth_spec (n i : N M) : TailRowAddr i < n ↔ i < TailDepth n :=
  addrPrefixCut_spec tailAddr_inside tailRowAddr_strict tailRowAddr_ge n i

theorem firstRowTape_bits (x : Real M) (i : N M) :
    bit (IU881.row M x 0) i = bit x (FirstRowAddr i) := by
  have q := unflatten_bit x 0 i
  rwa [at_read (unflatten_graph x) (0 : N M).ok,asN_v,view_eq] at q

theorem tailRowTape_bits (x : Real M) (i : N M) :
    bit (TailTape M x) i = bit x (TailRowAddr i) := tailTape_bit x i

theorem tape_prefix_exact_head_tail (n : N M) (x y : Real M) :
    TapePrefix M n x y ↔
      TapePrefix M (HeadDepth n) ((IU881.row M x 0)) ((IU881.row M y 0)) ∧
      TapePrefix M (TailDepth n) ((TailTape M x)) ((TailTape M y)) := by
  constructor
  · intro h
    exact ⟨fun i e => by rw [firstRowTape_bits,firstRowTape_bits]; exact h _ ((headDepth_spec n i).mpr e),
      fun i e => by rw [tailRowTape_bits,tailRowTape_bits]; exact h _ ((tailDepth_spec n i).mpr e)⟩
  · rintro ⟨H,T⟩ k h
    rcases casesN (lo k) with e | ⟨j,e⟩
    · have eq : FirstRowAddr (hi k) = k := by unfold FirstRowAddr; rw [← e,cp_undo_internal]
      have d := H _ ((headDepth_spec n _).mp (eq.symm ▸ h))
      rwa [firstRowTape_bits,firstRowTape_bits,eq] at d
    · have eq : TailRowAddr (cp j (hi k)) = k := by
        unfold TailRowAddr
        rw [lo_cp,hi_cp,← e,cp_undo_internal]
      have d := T _ ((tailDepth_spec n _).mp (eq.symm ▸ h))
      rwa [tailRowTape_bits,tailRowTape_bits,eq] at d


def HeadTailInterleaveBits (x y : Real M) (k : N M) :=
  if lo k = 0 then bit x (hi k) else bit y (cp (pred (lo k)) (hi k))

def HeadTailInterleave (x y : Real M) := tape (HeadTailInterleaveBits x y)

theorem fnHeadTailInterleave {x y : Γ → Real M} (dx : RV C x) (dy : RV C y) :
    FnV C (fun t => HeadTailInterleaveBits (x t) (y t)) :=
  let k := Num.norm (V.last C)
  Num.cond (k.lo.eq (Num.const 0)) (dx.up.bit.call k.hi) (dy.up.bit.call (k.lo.pred.cp k.hi))

theorem interleave_bits (x y : Real M) (k : N M) :
    bit (HeadTailInterleave x y) k = HeadTailInterleaveBits x y k := by
  rw [HeadTailInterleave,((fnHeadTailInterleave (C:=base M) (RV.const x) (RV.const y)).internal M.empty).bit_tape]
  unfold HeadTailInterleaveBits
  split <;> exact bit_bool _ _

theorem firstRowInterleave (x y : Real M) : IU881.row M (HeadTailInterleave x y) 0 = x := by
  apply Real.by_bit
  intro k
  rw [firstRowTape_bits,interleave_bits,HeadTailInterleaveBits,FirstRowAddr,lo_cp,hi_cp,ite_eq_left rfl]

theorem tailRowInterleave (x y : Real M) : TailTape M (HeadTailInterleave x y) = y := by
  apply Real.by_bit
  intro k
  rw [tailRowTape_bits,interleave_bits,HeadTailInterleaveBits,TailRowAddr,lo_cp,hi_cp,
    ite_eq_right (sn _),pred_s,cp_undo_internal]

theorem tape_exact_rectangle (n : N M) (x y z : Real M) :
    M.mem z.v (TapeCylinder M n (HeadTailInterleave x y)) ↔
      M.mem ((IU881.row M z 0)).v (TapeCylinder M (HeadDepth n) x) ∧
      M.mem ((TailTape M z)).v (TapeCylinder M (TailDepth n) y) := by
  have c (r : Real M) : M.mem r.v (IU882.C M) := (C_spec _).mpr ⟨r,rfl⟩
  simp only [tapeCylinder_spec,view_eq,and_iff_right (c _)]
  rw [tape_prefix_exact_head_tail,firstRowInterleave,tailRowInterleave]

theorem headTail_depth_widen (h t : N M) :
    ∃ n : N M, h ≤ HeadDepth n ∧ t ≤ TailDepth n := by
  let n := S (plus (FirstRowAddr h) (TailRowAddr t))
  have a : FirstRowAddr h < n := llt (leP _ _) (next _)
  have b : TailRowAddr t < n := llt (leQ _ _) (next _)
  exact ⟨n,.inr ((headDepth_spec _ _).mp a),.inr ((tailDepth_spec _ _).mp b)⟩


theorem head_row_event_literal (n : N M) (x : Real M) :
    RowEvent M n 0 x = TapeCylinder M (HeadDepth n) (IU881.row M x 0) := by
  apply M.ext
  intro y
  rw [rowEvent_spec,tapeCylinder_spec]
  apply and_congr_right
  intro _
  unfold RowMatch TapePrefix
  apply forall_congr'
  intro j
  rw [firstRowTape_bits,← headDepth_spec]
  rfl

theorem tail_row_event_literal (n i : N M) (x : Real M) :
    RowEvent M n (S i) x = RowEvent M (TailDepth n) i (TailTape M x) := by
  apply M.ext
  intro y
  rw [rowEvent_spec,rowEvent_spec]
  apply and_congr_right
  intro _
  unfold RowMatch
  apply forall_congr'
  intro j
  rw [tailTape_paired,← tailDepth_spec]
  simp only [TailRowAddr,lo_cp,hi_cp]

theorem shiftedLawBank_one (L : M.obj) : ShiftLawBank M L 1 = ShiftedRowLaws M L := by
  apply graphOn_eq (shiftLawBank_graph L 1) (shiftedRowLaws_graph L)
  intro i _
  rw [show plus 1 (asN M i) = S (asN M i) by change plus (S 0) _ = _; rw [sp,zp]]

theorem tailDepth_at_succ (n : N M) : TailDepth (S n) ≤ n := by
  exact (total _ _).resolve_right (fun h => by
    have t : TailRowAddr n < S n := (tailDepth_spec _ _).mpr h
    have v : S n ≤ TailRowAddr n := by
      rw [tailRowAddr_formula,ps]
      exact monoS (leP _ _)
    exact (nlt v) t)

theorem fold_pad_units {T one add mul F : M.obj} (op : ScalarProduct M T one add mul)
    (maps : Maps M M.omega T F) (k : N M) (units : ∀ i : N M, k ≤ i → read M F i.v = one)
    (n : N M) : k ≤ n → FoldProduct M T one mul F n = FoldProduct M T one mul F k := by
  apply D.ind (r:=fun n => k ≤ n → FoldProduct M T one mul F n = FoldProduct M T one mul F k) _ _ _ n
  · let j := Num.norm (V.root M)
    exact ((Num.const k).le j).imp ((vFoldProduct T one mul (V.const F) j).eq (V.const _))
  · intro h
    rw [anti h (zle _)]
  · intro j ih h
    rcases h with e | e
    · rw [e]
    · have h := ltS.mp e
      rw [fold_succ op maps,ih h,units j h,op.mul_one (fold_mem op maps k)]

theorem tail_factor_is_actual_prefix {Borel T one add mul laws : M.obj} (op : ScalarProduct M T one add mul)
    (μ : RowCylinderMeasures M Borel T one add laws) (n : N M) (x : Real M) :
    FoldProduct M T one mul (TailRowWeights M laws (S n) x) n =
      PrefixWeight M T one mul (ShiftedRowLaws M laws) (TailDepth (S n)) (TailTape M x) := by
  let t := TailDepth (S n)
  let F := TailRowWeights M laws (S n) x
  have f := tailRowWeights_maps μ (S n) x
  have μ' := shiftedRowCylinderMeasures μ
  have w (i : N M) : read M F i.v = read M (RowWeights M (ShiftedRowLaws M laws) t (TailTape M x)) i.v := by
    rw [tailRowWeights_read,rowWeights_read,tail_row_event_literal]
  have units (i : N M) (g : t ≤ i) : read M F i.v = one := by
    rw [w,rowWeights_read,rowEvent_full g]
    exact μ'.mass_one i
  rw [fold_pad_units op f t units n (tailDepth_at_succ n)]
  exact fold_congr op f (rowWeights_maps μ' t (TailTape M x)) t (fun i _ => w i)

theorem prefixWeight_actual_head_tail_cylinder {Borel T one add mul laws : M.obj}
    (op : ScalarProduct M T one add mul)
    (assoc : ∀ {a b c}, M.mem a T → M.mem b T → M.mem c T →
      Apply2 M mul (Apply2 M mul a b) c = Apply2 M mul a (Apply2 M mul b c))
    (μ : RowCylinderMeasures M Borel T one add laws) (n : N M) (x : Real M) :
    PrefixWeight M T one mul laws (S n) x =
      Apply2 M mul (read M (read M laws (0 : N M).v)
        (TapeCylinder M (HeadDepth (S n)) (IU881.row M x 0)))
        (PrefixWeight M T one mul (ShiftedRowLaws M laws) (TailDepth (S n)) (TailTape M x)) := by
  rw [prefixWeight_head_tail op assoc μ n x,head_row_event_literal,tail_factor_is_actual_prefix op μ]

theorem measured_tape_cylinder_head_tail {laws : M.obj}
    (μ : CodedRowProbabilities M (ActualBorel M) laws)
    (head : BorelProbability M (read M laws (0 : N M).v)) (ad : AD M) (n : N M) (x : Real M) :
    read M (ActualMeasure M (ProductClopen M laws)) (TapeCylinder M (S n) x) =
      CutMul M (read M (read M laws (0 : N M).v)
        (TapeCylinder M (HeadDepth (S n)) (IU881.row M x 0)))
        (read M (ActualMeasure M (ProductClopen M (ShiftLawBank M laws 1)))
          (TapeCylinder M (TailDepth (S n)) (TailTape M x))) := by
  have r := (actual_borel_product_probability ad μ).2 (S n) x
  let μ' := shifted_row_probabilities μ 1
  have t := (actual_borel_product_probability ad μ').2 (TailDepth (S n)) (TailTape M x)
  have assoc {a b c : M.obj} (A : M.mem a (NumberCuts M)) (B : M.mem b (NumberCuts M)) (C : M.mem c (NumberCuts M)) :
      Apply2 M (CutOperator M true) (Apply2 M (CutOperator M true) a b) c =
        Apply2 M (CutOperator M true) a (Apply2 M (CutOperator M true) b c) := by
    rw [cutOperator_read true A B,cutOperator_read true B C,
      cutOperator_read true (cutMul_mem A B) C,cutOperator_read true A (cutMul_mem B C)]
    exact cut_mul_assoc A B C
  have eq := prefixWeight_actual_head_tail_cylinder (numerical_product M) assoc μ n x
  rw [← shiftedLawBank_one] at eq
  rw [r,eq,← t]
  have A := head.1.2 _ (μ.has_cyl (HeadDepth (S n)) (IU881.row M x 0))
  have B := (actualMeasure_maps (ProductClopen M (ShiftLawBank M laws 1))).2 _
    (μ'.has_cyl (TailDepth (S n)) (TailTape M x))
  exact cutOperator_read true A B

end IU862.Native.Arithmetic
end
